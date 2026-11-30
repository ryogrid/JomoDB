/-
Port of `tests/repl_test.cpp`: drives the real `jomodb-cli`
binary as a subprocess through scripted sessions and compares
stdout BYTE-EXACTLY against the transcripts in the C++ test
(one counted check per transcript, plus targeted checks for
exit codes and stderr where the C++ checks them — and, for the
invocation failures, the exact stderr line from main.cpp).

How the CLI is driven (API evidence, Lean 4.36.0
`Init/System/IO.lean`): `IO.Process.spawn` supports
`Stdio.piped` for stdin/stdout/stderr, `IO.Process.Child.wait`
returns the exit code, `IO.Process.Child.kill` terminates the
child, and `IO.Process.output` runs a process to completion with
an optional stdin string, capturing stdout/stderr separately —
used for every scenario except kill, which needs the live pipes.
`Child.kill` sends SIGTERM (the toolchain offers no SIGKILL);
the CLI installs no SIGTERM handler, so the process dies without
running its shutdown path — the same observable crash semantics
the C++ kill -9 smoke test relies on (uncommitted work absent,
committed work intact after restart). The signal number itself
is the one deviation; see PORTING.md (P4).

CLI path resolution: the sibling of the test executable
(`IO.appDir` / "jomodb-cli" — the C++ test's argv[0]-sibling rule)
when it exists; else the `JOMODB_CLI` environment variable when
set; else ".lake/build/bin/jomodb-cli" relative to the working
directory (the suite is run from lean/).
-/
import JomoDB.Api
import Test.Harness

namespace Test.ReplTest

open JomoDB

private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  return s!"{scratchDir}/repl-{name}.db"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")
  removeQuiet (base ++ ".rebuild")

/-- Resolve the CLI binary (see the module header). -/
def cliPath : IO String := do
  let sibling := (← IO.appDir) / "jomodb-cli"
  if ← sibling.pathExists then
    return sibling.toString
  match ← IO.getEnv "JOMODB_CLI" with
  | some p => return p
  | none => return ".lake/build/bin/jomodb-cli"

/-- Run one scripted session to completion; returns
(exit code, stdout, stderr). -/
def runSession (cli db script : String) :
    IO (UInt32 × String × String) := do
  let out ← IO.Process.output
    { cmd := cli, args := #[db] } (some script)
  return (out.exitCode, out.stdout, out.stderr)

/-- One byte-exact transcript check (with a diff dump on failure
to stderr, like the C++ `check_transcript`). -/
def checkTranscript (h : Harness) (scenario actual expected : String) :
    IO Unit := do
  h.checks.modify (· + 1)
  if actual != expected then
    h.failures.modify (· + 1)
    IO.eprintln
      s!"FAIL: {scenario}: transcript mismatch\n--- expected ---\n{expected}--- actual ---\n{actual}---"

def exampleAndPersistence (h : Harness) (cli : String) : IO Unit := do
  let db ← scratchPath "example"
  cleanup db
  let (code, out, _) ← runSession cli db
    ("begin\n" ++
     "put apple red\n" ++
     "put banana yellow\n" ++
     "put cherry dark red\n" ++
     "get apple\n" ++
     "scan a c\n" ++
     "commit\n" ++
     "begin\n" ++
     "del banana\n" ++
     "scan\n" ++
     "rollback\n" ++
     "begin\n" ++
     "get banana\n" ++
     "commit\n" ++
     "quit\n")
  checkEq h code 0 "example session: exit code"
  checkTranscript h "example session" out
    (s!"JomoDB REPL — opened {db} (created)\n" ++
     "ok\n" ++ "ok\n" ++ "ok\n" ++ "ok\n" ++
     "red\n" ++
     "apple = red\n" ++
     "banana = yellow\n" ++
     "(2 entries)\n" ++
     "ok\n" ++ "ok\n" ++ "ok\n" ++
     "apple = red\n" ++
     "cherry = dark red\n" ++
     "(2 entries)\n" ++
     "ok\n" ++ "ok\n" ++
     "yellow\n" ++
     "ok\n" ++
     "bye\n")
  let (code2, out2, _) ← runSession cli db
    ("begin\n" ++
     "get apple\n" ++
     "get cherry\n" ++
     "scan b\n" ++
     "scan\n" ++
     "commit\n" ++
     "quit\n")
  checkEq h code2 0 "persistence: exit code"
  checkTranscript h "persistence" out2
    (s!"JomoDB REPL — opened {db} (recovered)\n" ++
     "ok\n" ++
     "red\n" ++
     "dark red\n" ++
     "banana = yellow\n" ++
     "cherry = dark red\n" ++
     "(2 entries)\n" ++
     "apple = red\n" ++
     "banana = yellow\n" ++
     "cherry = dark red\n" ++
     "(3 entries)\n" ++
     "ok\n" ++
     "bye\n")
  cleanup db

def errorsAndEof (h : Harness) (cli : String) : IO Unit := do
  let db ← scratchPath "errors"
  cleanup db
  let bigKey := String.ofList (List.replicate 1025 'k')
  let bigValue := String.ofList (List.replicate 5000 'v')
  let script :=
    "put x y\n" ++
    "get x\n" ++
    "commit\n" ++
    "rollback\n" ++
    "begin\n" ++
    "begin\n" ++
    "get nosuch\n" ++
    "del nosuch\n" ++
    "bogus cmd\n" ++
    "put\n" ++
    "get\n" ++
    "del\n" ++
    "scan q z\n" ++
    "\n" ++
    s!"put {bigKey} v\n" ++
    s!"put bigval {bigValue}\n" ++
    "put marker alive\n" ++
    "commit\n" ++
    "begin\n" ++
    "put temp ephemeral\n"
  -- No quit: EOF with a transaction active rolls it back.
  let (code, out, _) ← runSession cli db script
  checkEq h code 0 "errors and EOF: exit code"
  checkTranscript h "errors and EOF" out
    (s!"JomoDB REPL — opened {db} (created)\n" ++
     "error: no active transaction (use 'begin')\n" ++
     "error: no active transaction (use 'begin')\n" ++
     "error: no active transaction (use 'begin')\n" ++
     "error: no active transaction (use 'begin')\n" ++
     "ok\n" ++
     "error: transaction already active\n" ++
     "(not found)\n" ++
     "(not found)\n" ++
     "error: unknown command 'bogus'\n" ++
     "error: usage: put <key> <value...>\n" ++
     "error: usage: get <key>\n" ++
     "error: usage: del <key>\n" ++
     "(0 entries)\n" ++
     "[KeyTooLarge] key too large\n" ++
     "[ValueTooLarge] value too large\n" ++
     "ok\n" ++ "ok\n" ++ "ok\n" ++ "ok\n" ++
     "bye\n")
  let (code2, out2, _) ← runSession cli db
    "begin\nget marker\nget temp\ncommit\nquit\n"
  checkEq h code2 0 "EOF rollback: exit code"
  checkTranscript h "EOF rollback" out2
    (s!"JomoDB REPL — opened {db} (recovered)\n" ++
     "ok\n" ++
     "alive\n" ++
     "(not found)\n" ++
     "ok\n" ++
     "bye\n")
  cleanup db

def killSmoke (h : Harness) (cli : String) : IO Unit := do
  let db ← scratchPath "kill9"
  cleanup db
  let (code, out, _) ← runSession cli db
    "begin\nput keep committed\ncommit\nquit\n"
  checkEq h code 0 "kill9 setup: exit code"
  checkTranscript h "kill9 setup" out
    (s!"JomoDB REPL — opened {db} (created)\n" ++
     "ok\nok\nok\nbye\n")
  -- Session 2: begin + an acknowledged put, then kill the
  -- process mid-transaction (Child.kill; see the header).
  let child ← IO.Process.spawn
    { cmd := cli, args := #[db],
      stdin := .piped, stdout := .piped, stderr := .null }
  let (stdinH, child) ← child.takeStdin
  let banner ← child.stdout.getLine
  checkEq h banner s!"JomoDB REPL — opened {db} (recovered)\n"
    "kill9: banner"
  stdinH.putStr "begin\n"
  stdinH.flush
  checkEq h (← child.stdout.getLine) "ok\n" "kill9: begin ok"
  stdinH.putStr "put ghost uncommitted\n"
  stdinH.flush
  checkEq h (← child.stdout.getLine) "ok\n" "kill9: put ok"
  child.kill
  let _ ← child.wait
  let (code3, out3, _) ← runSession cli db
    ("begin\n" ++
     "get ghost\n" ++
     "get keep\n" ++
     "scan\n" ++
     "commit\n" ++
     "quit\n")
  checkEq h code3 0 "kill9 restart: exit code"
  checkTranscript h "kill9 restart" out3
    (s!"JomoDB REPL — opened {db} (recovered)\n" ++
     "ok\n" ++
     "(not found)\n" ++
     "committed\n" ++
     "keep = committed\n" ++
     "(1 entries)\n" ++
     "ok\n" ++
     "bye\n")
  cleanup db

def invocationFailures (h : Harness) (cli : String) : IO Unit := do
  -- No argument: usage on stderr, exit 1 (the C++ asserts the
  -- exit code; the stderr text is main.cpp's, checked exactly).
  let out ← IO.Process.output { cmd := cli, args := #[] }
  checkEq h out.exitCode 1 "invocation: no args exit 1"
  checkEq h out.stderr "usage: jomodb-cli <dbfile>\n"
    "invocation: no args usage on stderr"
  checkEq h out.stdout "" "invocation: no args stdout empty"
  -- Unopenable path: cannot-open line on stderr, exit 1.
  let out2 ← IO.Process.output
    { cmd := cli, args := #["/nonexistent-dir/db.db"] }
  checkEq h out2.exitCode 1 "invocation: cannot open exit 1"
  checkEq h out2.stderr
    "jomodb-cli: cannot open '/nonexistent-dir/db.db': [Io] I/O error\n"
    "invocation: cannot open line on stderr"
  checkEq h out2.stdout "" "invocation: cannot open stdout empty"

def crlfSession (h : Harness) (cli : String) : IO Unit := do
  let db ← scratchPath "crlf"
  cleanup db
  let (code, out, _) ← runSession cli db
    ("begin\r\n" ++
     "put crlf works\r\n" ++
     "get crlf\r\n" ++
     "commit\r\n" ++
     "quit\r\n")
  checkEq h code 0 "CRLF session: exit code"
  checkTranscript h "CRLF session" out
    (s!"JomoDB REPL — opened {db} (created)\n" ++
     "ok\n" ++ "ok\n" ++ "works\n" ++ "ok\n" ++ "bye\n")
  cleanup db

def run (h : Harness) : IO Unit := do
  let cli ← cliPath
  exampleAndPersistence h cli
  errorsAndEof h cli
  killSmoke h cli
  invocationFailures h cli
  crlfSession h cli

end Test.ReplTest
