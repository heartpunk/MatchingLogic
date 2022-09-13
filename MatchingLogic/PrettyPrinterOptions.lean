import Lean.Data.Options 

open Lean 

namespace ML

register_option Pattern.pp_interpret_hiding : Bool := {
  defValue := false
  descr := "Specifies whether to display `Pattern.interpret I e φ` simply as `∥φ∥` or not."
}