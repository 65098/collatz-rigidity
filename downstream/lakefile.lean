import Lake
open Lake DSL System

package «collatz-papers» where version := v!"0.2.2"

private def preparePaper (dir : FilePath) (name : String) : FetchM (Job Unit) :=
  Job.async do
    proc {
      cmd := "python3"
      args := #["../scripts/prepare_downstream.py", name]
      cwd := some dir
    }
    let digest ← IO.FS.readFile (dir / ".." / ".lake" / "paper-imports" / (name ++ ".sha256"))
    addTrace <| .ofHash (pureHash digest) name

target exportI pkg : Unit := preparePaper pkg.dir "PaperI"
target exportII pkg : Unit := preparePaper pkg.dir "PaperII"

@[default_target] lean_lib CollatzPaperI where
  srcDir := ".."
  roots := #[`Collatz.PaperI]
  extraDepTargets := #[`exportI]

@[default_target] lean_lib CollatzPaperII where
  srcDir := ".."
  roots := #[`Collatz.PaperII]
  extraDepTargets := #[`exportII]
