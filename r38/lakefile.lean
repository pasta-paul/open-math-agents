import Lake
open Lake DSL

package «r38» where
  weakLeanArgs := #["--tstack=1000000"]

lean_lib «R38» where

@[default_target]
lean_exe «r38check» where
  root := `R38
