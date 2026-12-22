# Which side has finite injective dimension?

Fix the field k. The last part of the construction takes place in a derived
category of differential graded modules. For an object T, write thick(T)
for the smallest full triangulated subcategory containing T and closed under
direct summands. Write D for k-linear duality.

## An obstruction to a second duality

The substitution constructed in [Part23](../../GorensteinSymmetry/Part23/FinalAlgebraFF.lean)
is fully faithful. Its multiplicities prevent the simple at a chosen vertex
from lying in its image. [WindowSimples](../../GorensteinSymmetry/Part4/WindowSimples.lean)
uses the dimension of degree-zero cohomology to prove this exclusion.

The correction step has to preserve that obstruction. In the three-layer
construction let π be the localization functor and j its fully faithful
right adjoint. If f is the substitution and g its left adjoint, the
[correction system](../../GorensteinSymmetry/Part4/CorrSystemBuild.lean)
keeps an isomorphism πG ≅ gπ at every step. Thus the right adjoint F of G
satisfies Fj ≅ jf. After correction the counit is invertible on compact
local objects. A preimage there for the image under j of the omitted simple
would yield a preimage for the original simple. See
[FinalAssembly](../../GorensteinSymmetry/Part4/FinalAssembly.lean).

[Gluing](../../GorensteinSymmetry/Part5/ArrowGluing.lean) and
[amplitude reduction](../../GorensteinSymmetry/Part5/AmplitudeReduction.lean)
give a tilting object T in thick(T) and a compact object Z such that

* Hom(Z, X) vanishes for every X in thick(T).
* Hom(T[i], Z) is nonzero for some integer i.

If an object S of thick(T) supplied the missing Serre pairing, it would
identify Hom(T[i], Z) with D Hom(Z, S[i]). Since S[i] belongs to thick(T),
the latter vanishes. This contradicts the second property.

## From duality to the ordinary algebra

The [tilting construction](../../GorensteinSymmetry/Part5/TiltingToCounterexample.lean)
takes the **opposite** of a small copy of the endomorphism algebra of T.
Call the resulting algebra R. Write DR for the k-linear dual of R with
its natural bimodule actions.

| Regular module | Equivalent condition for finite injective dimension | Outcome |
| --- | --- | --- |
| R on the left | DR has finite projective dimension on the right | The available Serre pairings give this finiteness. |
| R on the right | DR has finite projective dimension on the left | Finiteness would give the impossible object S above. |

[DualRegularDimension](../../GorensteinSymmetry/Ordinary/DualRegularDimension.lean)
proves both equivalences. In [the statement](../../GorensteinSymmetry/Statement.lean)
the second module is `ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ`. Under the additive identification
of Aᵐᵒᵖ with A, left multiplication by the opposite of a sends x to xa.
This represents the right regular module of the original algebra.
