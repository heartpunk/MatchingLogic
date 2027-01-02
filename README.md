## Lean formalization of Applicative Matching Logic 

This is a fork of the [ILDS AML-Lean MatchingLogic project](https://gitlab.com/ilds/aml-lean/MatchingLogic). The original authors are credited below, and the project retains its MIT license.

Our aim is to keep the mathematics intact while updating the formalization to Lean and Mathlib 4.36.0. We also made a few practical changes, such as importing only the Mathlib modules the library needs.

**Verification scope:** this branch enables the upstream Soundness.lean tail and checks Proof.soundness as part of the default build. The default build also checks substitution-context congruence under explicit binder admissibility; unrestricted derivability congruence remains an open problem, recorded as a specification. The unfinished sort inference in Sorted.lean is not imported by the default library.

The technical report describes [this release](https://gitlab.com/ilds/aml-lean/MatchingLogic/-/tags/stage-1)

### Team
[Horațiu Cheval](https://cs.unibuc.ro/~hcheval/)  

#### Former members
[Andrei Burdușa](https://gitlab.com/andreiburdusa) \
[Bogdan Macovei](https://cs.unibuc.ro/~bmacovei/)


### For developers
Download project and get precompiled mathlib oleans with 
``` 
git clone https://gitlab.com/ilds/aml-lean/MatchingLogic.git 
lake update 
lake exe cache get
```
