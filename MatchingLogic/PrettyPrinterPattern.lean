import MatchingLogic.Pattern 
import MatchingLogic.Substitution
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


-- @[delab app.ML.Pattern.shiftEvar] def delabShiftEvar : Delab := do 
--   let e ← getExpr 
--   guard $ e.getAppNumArgs == 4
--   let signature ← withAppFn $ withAppFn $ withAppFn $ withAppArg $ Delaborator.delab 
--   let pattern ← withAppFn $ withAppFn $ withAppArg $ Delaborator.delab  
--   let place ← withAppFn $ withAppArg $ Delaborator.delab 
--   let cutoff ← withAppArg Delaborator.delab 
--   if place == Syntax.mkNumLit "1" && cutoff == Syntax.mkNumLit "0" then 
--     `(⇑ᵉ$pattern)
--   else if place == Syntax.mkNumLit "1" && cutoff == Syntax.mkNumLit "1" then 
--     `(⇑ᵉ₁$pattern)
--   else
--     `(⇑ᵉ$pattern $place $cutoff)
