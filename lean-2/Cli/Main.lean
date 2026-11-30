/-
`jomodb-cli`: the REPL client — port of `src/cli/main.cpp`
(08-client-repl.md). Byte-exact output against the C++ original:
every user-visible string below is copied from main.cpp.

Argument handling: Lean's compiled `main` receives the argument
list WITHOUT the program name (verified empirically against this
toolchain: `main (args : List String)` sees exactly the arguments
after argv[0]), so the C++ `argc != 2` usage case is
`args.length != 1` here.

Line input: `IO.FS.Stream.getLine` returns the line INCLUDING its
trailing '\n' (also verified empirically; a CRLF line arrives as
"...␍\n"), so the loop strips one trailing '\n' and then ONE
trailing '\r', mirroring std::getline + main.cpp's CRLF tolerance.
An empty return is EOF.

Output: normal output goes through the stdout stream; `get` /
`scan` values are written as raw bytes (`Stream.write`) so a
non-UTF-8 value is printed byte-faithfully, as the C++ prints the
raw byte string. The prompt decision uses the POSIX shim's
`::isatty(0)` binding (`JomoDB.posixIsatty`), exactly main.cpp's
`::isatty(STDIN_FILENO)`.
-/
import JomoDB

open JomoDB

namespace Cli

/-- main.cpp `error_message`: the text after the bracketed name. -/
def errorMessage : Error → String
  | .NotFound => "not found"
  | .TxAborted => "transaction aborted and rolled back"
  | .TxNotActive => "transaction is not active"
  | .DbClosed => "database is closed"
  | .InvalidArgument => "invalid argument"
  | .KeyTooLarge => "key too large"
  | .ValueTooLarge => "value too large"
  | .BufferFull => "buffer pool full; transaction aborted and rolled back"
  | .Io => "I/O error"
  | .Corrupt => "database is corrupt"

/-- main.cpp `finishes_transaction` (07 section 3): every error
except these four finishes (aborts) the transaction. -/
def finishesTransaction (e : Error) : Bool :=
  match e with
  | .NotFound | .InvalidArgument | .KeyTooLarge | .ValueTooLarge => false
  | _ => true

/-- The exact help text of main.cpp `print_help` (verbatim,
including the two-space indents). -/
def helpText : String :=
  "commands:\n" ++
  "  begin              start a transaction\n" ++
  "  put <key> <value>  insert or overwrite an entry (the value may contain spaces)\n" ++
  "  get <key>          print an entry's value\n" ++
  "  del <key>          delete an entry\n" ++
  "  scan [start] [end] list entries with start <= key < end\n" ++
  "  commit             commit the active transaction\n" ++
  "  rollback           roll back the active transaction\n" ++
  "  help               print this list\n" ++
  "  quit               roll back any active transaction and exit\n"

private def isSep (c : Char) : Bool := c == ' ' || c == '\t'

/-- main.cpp `take_token`: splits off the first space/tab-delimited
token; the remainder is the rest of the line verbatim after the
separators following the token are skipped. -/
def takeToken (s : String) : String × String :=
  let chars := s.toList.dropWhile isSep
  let (tok, rest0) := chars.span (fun c => !isSep c)
  let rest := rest0.dropWhile isSep
  (String.ofList tok, String.ofList rest)

/-- Strips ONE trailing `c` from a character list, if present. -/
private def stripOne (cs : List Char) (c : Char) : List Char :=
  match cs.reverse with
  | x :: xs => if x == c then xs.reverse else cs
  | [] => cs

/-- getLine normalization: drop the trailing '\n' getLine keeps,
then ONE trailing '\r' (main.cpp's CRLF tolerance). -/
def normalizeLine (raw : String) : String :=
  String.ofList (stripOne (stripOne raw.toList '\n') '\r')

/-- One REPL session: the Db, the streams, and the (at most one)
active transaction. -/
structure Session where
  db : Db
  stdin : IO.FS.Stream
  stdout : IO.FS.Stream
  txRef : IO.Ref (Option Tx)

namespace Session

def outStr (s : Session) (text : String) : IO Unit :=
  s.stdout.putStr text

def outBytes (s : Session) (bytes : ByteArray) : IO Unit :=
  s.stdout.write bytes

/-- main.cpp `print_error` (to stdout, as in the C++). -/
def printError (s : Session) (e : Error) : IO Unit :=
  s.outStr s!"[{e.toString}] {errorMessage e}\n"

/-- main.cpp `report_tx_error`: print, and drop the handle iff
the error finished the transaction. -/
def reportTxError (s : Session) (e : Error) : IO Unit := do
  s.printError e
  if finishesTransaction e then
    s.txRef.set none

def noTxError (s : Session) : IO Unit :=
  s.outStr "error: no active transaction (use 'begin')\n"

def doBegin (s : Session) : IO Unit := do
  if (← s.txRef.get).isSome then
    s.outStr "error: transaction already active\n"
    return
  match ← s.db.begin with
  | .error es => s.printError es.error
  | .ok tx =>
    s.txRef.set (some tx)
    s.outStr "ok\n"

def doPut (s : Session) (tx : Tx) (rest : String) : IO Unit := do
  let (key, value) := takeToken rest
  if key.isEmpty then
    s.outStr "error: usage: put <key> <value...>\n"
    return
  match ← tx.put key.toByteArray value.toByteArray with
  | .ok () => s.outStr "ok\n"
  | .error es => s.reportTxError es.error

def doGet (s : Session) (tx : Tx) (rest : String) : IO Unit := do
  let (key, _) := takeToken rest
  if key.isEmpty then
    s.outStr "error: usage: get <key>\n"
    return
  match ← tx.get key.toByteArray with
  | .ok value =>
    s.outBytes value
    s.outBytes "\n".toByteArray
  | .error es =>
    if es.error == .NotFound then
      s.outStr "(not found)\n"
    else
      s.reportTxError es.error

def doDel (s : Session) (tx : Tx) (rest : String) : IO Unit := do
  let (key, _) := takeToken rest
  if key.isEmpty then
    s.outStr "error: usage: del <key>\n"
    return
  match ← tx.delete_ key.toByteArray with
  | .ok () => s.outStr "ok\n"
  | .error es =>
    if es.error == .NotFound then
      s.outStr "(not found)\n"
    else
      s.reportTxError es.error

def doScan (s : Session) (tx : Tx) (rest : String) : IO Unit := do
  let (start, rest1) := takeToken rest
  let (end_, _) := takeToken rest1
  match ← tx.scanRange start.toByteArray end_.toByteArray with
  | .error es => s.reportTxError es.error
  | .ok entries =>
    for entry in entries do
      s.outBytes entry.key
      s.outStr " = "
      s.outBytes entry.value
      s.outBytes "\n".toByteArray
    s.outStr s!"({entries.size} entries)\n"

def doCommit (s : Session) : IO Unit := do
  match ← s.txRef.get with
  | none => s.noTxError
  | some tx =>
    let result ← tx.commit
    s.txRef.set none  -- commit ends the transaction either way
    match result with
    | .ok () => s.outStr "ok\n"
    | .error es => s.printError es.error

def doRollback (s : Session) : IO Unit := do
  match ← s.txRef.get with
  | none => s.noTxError
  | some tx =>
    let result ← tx.rollback
    s.txRef.set none  -- rollback ends the transaction either way
    match result with
    | .ok () => s.outStr "ok\n"
    | .error es => s.printError es.error

/-- main.cpp `dispatch`: false ends the session (quit / exit). -/
def dispatch (s : Session) (line : String) : IO Bool := do
  let (cmd, rest) := takeToken line
  if cmd.isEmpty then
    return true  -- blank line
  if cmd == "quit" || cmd == "exit" then
    return false
  if cmd == "help" then
    s.outStr helpText
  else if cmd == "begin" then
    s.doBegin
  else if cmd == "commit" then
    s.doCommit
  else if cmd == "rollback" then
    s.doRollback
  else if cmd == "put" || cmd == "get" || cmd == "del" || cmd == "scan" then
    match ← s.txRef.get with
    | none => s.noTxError
    | some tx =>
      if cmd == "put" then s.doPut tx rest
      else if cmd == "get" then s.doGet tx rest
      else if cmd == "del" then s.doDel tx rest
      else s.doScan tx rest
  else
    s.outStr s!"error: unknown command '{cmd}'\n"
  return true

/-- main.cpp `Repl::shutdown`: roll back any active transaction,
then shut the Db down (which closes its files since D17);
nothing is printed. -/
def shutdown (s : Session) : IO Unit := do
  match ← s.txRef.get with
  | some tx =>
    let _ ← tx.rollback
    s.txRef.set none
  | none => pure ()
  let _ ← s.db.shutdown

partial def loop (s : Session) (interactive : Bool) : IO Unit := do
  if interactive then
    s.outStr "jomodb> "
  -- Flush so a scripted driver sees each response before the
  -- loop blocks waiting for the next line (main.cpp).
  s.stdout.flush
  let raw ← s.stdin.getLine
  if raw.isEmpty then
    return  -- EOF
  if ← s.dispatch (normalizeLine raw) then
    s.loop interactive

def run (s : Session) : IO UInt32 := do
  let interactive ← posixIsatty 0
  s.loop interactive
  s.shutdown
  s.outStr "bye\n"
  s.stdout.flush
  return 0

end Session

end Cli

/-- `jomodb-cli <dbfile>` (main.cpp `main`). Lean's `main` args
exclude the program name, so `argc != 2` is `args.length != 1`. -/
def main (args : List String) : IO UInt32 := do
  if args.length != 1 then
    IO.eprint "usage: jomodb-cli <dbfile>\n"
    (← IO.getStderr).flush
    return 1
  let path := args[0]!
  -- Db.open creates the database iff the file does not exist, so
  -- existence beforehand decides the banner (main.cpp).
  let existed ← (System.FilePath.mk path).pathExists
  match ← Db.open path with
  | .error es =>
    IO.eprint
      s!"jomodb-cli: cannot open '{path}': [{es.error.toString}] {Cli.errorMessage es.error}\n"
    (← IO.getStderr).flush
    return 1
  | .ok db =>
    let stdout ← IO.getStdout
    stdout.putStr
      s!"JomoDB REPL — opened {path} ({if existed then "recovered" else "created"})\n"
    let session : Cli.Session :=
      { db, stdin := ← IO.getStdin, stdout, txRef := ← IO.mkRef none }
    Cli.Session.run session
