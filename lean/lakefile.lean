import Lake
open Lake DSL

package «two_parity_inducibility» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «TwoParity» where

@[default_target]
lean_exe «two_parity_check» where
  root := `Main
