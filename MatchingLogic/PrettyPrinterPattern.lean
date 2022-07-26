import MatchingLogic.Pattern 
import Lean 

set_option autoImplicit false 

open Lean PrettyPrinter Delaborator SubExpr 

namespace ML.Pattern 

@[delab app.ML.Pattern.mu] def delabMu : Delab := do 
  let arg ← withAppArg delab 
  `(μ $arg)

@[delab app.ML.Pattern.existential] def delabExistential : Delab := do 
  let arg ← withAppArg delab 
  `(∃∃ $arg)

