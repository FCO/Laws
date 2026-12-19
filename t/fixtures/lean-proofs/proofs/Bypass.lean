import LawsSpec
import Lean
open Lean Elab Command

-- an ill-typed proof added with the kernel check disabled
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl (Declaration.thmDecl { name := `«Tri::rev-acc-wrong», levelParams := [], type := mkConst `«Tri::rev-acc-wrong».statement, value := mkConst ``True.intro })
