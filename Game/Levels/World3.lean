import Game.Levels.World3.L01_NatTransId
import Game.Levels.World3.L02_NatTransVcomp
import Game.Levels.World3.L03_VcompAssoc
import Game.Levels.World3.L04_VcompIdentity
import Game.Levels.World3.L05_Hcomp
import Game.Levels.World3.L06_HcompAssoc
import Game.Levels.World3.L07_HcompIdentity
import Game.Levels.World3.L08_Interchange
import Game.Levels.World3.L09_WhiskerLeft
import Game.Levels.World3.L10_WhiskerRight
import Game.Levels.World3.L11_NaturalityProd
import Game.Levels.World3.L12_FunctorCategory
import Game.Levels.World3.L13_ComponentIso
import Game.Levels.World3.L14_NaturalityPointwiseInverse
import Game.Levels.World3.L15_NatIsoComponents
import Game.Levels.World3.L16_EquivalenceReflectsIso
import Game.Levels.World3.L17_EquivalenceFF

Game "YonedaGame"

World "World3"
Title "World 3: Natural transformations"

Introduction "
Whereas functors map between categories, natural transformations map between functors (that themselves must both map between the same categories).

This is the last layer of maps between things of a lower level we will introduce. Natural transformation themselves are historically very important. When Eilenberg and Mac Lane found one and lacked the formalism to describe this general phenomenon, they also had to define categories, objects, morphisms, and functors to be able to define natural transformations.

A natural transformation `α` consists of one piece of data:
- For all objects `X` in `C`, a morphism from `F.obj X` to `G.obj X` in `D`
It also contains just one axiom, the naturality square:
- This requires that for all morphisms `f: X ⟶ Y` in `C`, `F.map f ≫ α Y = α X ≫ G.map f`

$$
\\begin{CD}
F(X) @>{F.map(f)}>> F(Y) \\\\ %
@V{\\alpha_X}VV @VV{\\alpha_Y}V \\\\ %
G(X) @>{G.map(f)}>> G(Y)
\\end{CD}
$$

It should be noted that whereas a functor consists of two maps, one mapping objects and one mapping morphisms, a natural transformation is instead a family of maps (called the components) between objects in `D`, one map per object in `C`.

Here's an example of a natural transformation, given by Leinster in Basic Category Theory:
- Let `CRing` be the group of commutative rings and `Mon` be the category of monoids
- Let `R` be a commutative ring
- Let `M(R)` be the monoid of `n` by `n` matrices (let's fix some `n`) over `R`
- Let `F: CRing ⥤ Mon` be a functor that maps commutative rings `R` to the corresponding monoid `M(R)`
- Let `G: CRing ⥤ Mon` be a forgetful functor that maps commutative rings to their multiplicative monoid `U(R)`, forgetting the rest of the ring structure
- Then the determinant, for each ring `R`, maps from `M(R)` to `U(R)`, making it a natural transformation
- The naturality requirement is that for any ring homomorphism `f: R ⟶ S` between commutative rings: the following are equal for a `n` by `n` matrix `m` over `R`, `f(det(m))` yields the same element in `S` as applying `f` to every element of `m`, then computing the determinant of that matrix over `S`
- Since this naturality requirement is in fact satisfied, this means that the determinant is the same thing across every ring
"
