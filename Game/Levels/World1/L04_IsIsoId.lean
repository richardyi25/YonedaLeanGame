import Game.Levels.World1.L03_OverCategory

Game "YonedaGame"

open Yoneda

universe u v w

World "World1"
Level 4

Title "Identity arrows are isomorphisms"

Introduction "
In category theory, an isomorphism is a morphism that has an inverse. For a morphism `f: X ⟶ Y` to have an inverse, there must exist a morphism `g: Y ⟶ X` such that `f ≫ g = 𝟙X` and `g ≫ f = 𝟙Y`.

If two objects have an isomorphism, then they are isomorphic to each other.

Let's look at what the notion of isomorphism means in some categories:
- For groups, abelian groups, monoids, rings: the category isomorphisms are just isomorphisms in the respective algebraic structure
- For vector spaces over a fixed field, the isomorphisms are linear isomorphisms
- For topological spaces, the isomorphisms are homeomorphisms
- For sets, the isormphisms are set bijections
- For the one-object monoid category, the ismorphisms are the the invertible elements of the monoid

Here is the definition in Lean:
```
def IsIso {C : Type u} [Category C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y
```

We can also think of an isomorphism as two morphisms, a forward `hom` and backward `inv`, satisfying the inverse relationships:
```
structure Iso {C : Type u} [Category C] (X Y : C) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  hom_inv_id : hom ≫ inv = 𝟙 X
  inv_hom_id : inv ≫ hom = 𝟙 Y
```

For this problem, prove that the identity morphism is its own inverse and therefore is an isomorphism.
"

/-- - Use `unfold IsIso` to unfold the definition of `IsIso` in the goal
- The goal becomes a `∃ g : P g` statement. Use `exists g` where `g` is the object you think satisfies `P g`. Hint: You can type `𝟙` by typing `\b1`
- Once you've found it, the goal becomes in the form of `𝟙X ≫ g = 𝟙X ∧ g ≫ 𝟙X = 𝟙X` (where `g` is the object you chose in the last step). If you want, you can split the goal up into two goals: `𝟙X ≫ g = 𝟙X` and `g ≫ 𝟙X = 𝟙X` using `constructor`
-/
Statement {C : Type u} [hC : Category C] (X : C) : IsIso (𝟙 X) := by
  unfold IsIso
  refine ⟨𝟙 X, ?_⟩
  constructor
  · exact Category.id_comp (𝟙 X)
  · exact Category.comp_id (𝟙 X)

theorem Yoneda.IsIso.id {C : Type u} [Category C] (X : C) : IsIso (𝟙 X) := by
  unfold IsIso
  refine ⟨𝟙 X, ?_⟩
  constructor
  · exact Category.id_comp (𝟙 X)
  · exact Category.comp_id (𝟙 X)

NewTheorem Yoneda.IsIso.id
DisabledTheorem Yoneda.IsIso.id

Conclusion "
We also use the symbol ≅ to represent `Iso`. You can type this symbol with `\\iso`.
```
infix:20 \" ≅ \" => Iso
```
"
