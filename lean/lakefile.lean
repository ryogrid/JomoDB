import Lake
open Lake DSL

package jomodb where
  -- JomoDB: Lean 4 port of the C++23 embedded key-value store.
  -- The C++ implementation in ../src and ../include is the ground
  -- truth; see PORTING.md for the module mapping and deviations.

/-- The POSIX shim behind `JomoDB.File` (native/posix_io.c): the
one place the platform C interface is wrapped, exactly the role
decision D2 assigns to the C++ `File` class. Lean's `IO.FS.Handle`
has neither positioned I/O (no seek) nor fsync; see PORTING.md. -/
extern_lib «jomodb-posix» pkg := do
  let srcJob ← inputTextFile <| pkg.dir / "native" / "posix_io.c"
  let oFile := pkg.buildDir / "posix_io.o"
  let oJob ← buildO oFile srcJob
    (weakArgs := #["-I", (← getLeanIncludeDir).toString])
    (compiler := "cc")
  buildStaticLib (pkg.buildDir / nameToStaticLib "jomodb-posix") #[oJob]

@[default_target]
lean_lib JomoDB where
  roots := #[`JomoDB]

/-- The formal-proof development (see TODO-PROOF.md): theorems about
the implementation above, in `Proofs/`, rooted at `Proofs.lean`.
Proofs are part of the default build so a `sorry` or a broken proof
fails `lake build` like any other compile error. -/
@[default_target]
lean_lib Proofs where
  roots := #[`Proofs]

/-- The test-suite modules (harness + one module per C++ test
program), claimed so the `jomodb-test` executable can import them. -/
lean_lib JomoDBTest where
  globs := #[Glob.submodules `Test]

@[default_target]
lean_exe «jomodb-test» where
  root := `Test.Main

@[default_target]
lean_exe «jomodb-cli» where
  root := `Cli.Main
