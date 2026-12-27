import Game.Metadata

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World1"
Level 1

Title "The product category"

Introduction "
Here's a list of some example categories from your favorite areas of math:
- The category of groups, whose objects are groups and morphisms are group homomorphisms
- The categories of abelian groups, monoids, rings, whose objects are those things and morphisms are homomorphisms within that algebra
- The category of vector spaces over a fixed field, whose objects are vector spaces and morphisms are linear maps between them
- The category of topological spaces whose morphisms are continuous maps between the spaces
- The category of sets, whose morphisms are any functions between the sets
- The one-object monoid category. It can be shown that if a category has only one object, then its morphisms behave exactly like monoid elements.

In this game, we will not be proving facts about specific categories, since these proofs generally amount to just finding which algebraic properties correspond with category theory theorems and just matching them up. Instead, let's look at some ways to create new categories from existing general categories, starting with the product category.

If `C` and `D` are categories, there's a category `C × D` whose objects are a pair of objects, one from `C` and one from `D`, and morphisms are a pair morphisms, one from `C` and one from `D`. These facts have already been supplied in Lean:
```
Hom X Y := (X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)
id X := (𝟙 X.1, 𝟙 X.2)
comp f g := (f.1 ≫ g.1, f.2 ≫ g.2)
```

Prove that `C × D` is a category by showing that the three category axioms are satisfied.
"

/-- Some Lean tips for the first goal:
- We have a for-all statement in the goal. This means we can introduce them as hypotheses. Use `intro X Y f` to bring them in
- After doing this, we have an equals sign in the goal, and the type of things that must be equal is a complex type. The thing that defines what is considered equal for a complex type is called an extensionality theorem. Apply it here by using `ext`
- A pair `(a, b)` equals `(c, d)` if and only if `a = c` and `b = d`, which is what `ext` gave us, and our first goal has been split into these two goals. Use `dsimp only` to clean up the goal
- Now we have a theorem of the form `𝟙X ≫ X = X`. This is exactly what the `Category.id_comp` axiom is, so use it through `rw [Category.id_comp]`
-/
@[instance_reducible, instance]
Statement
    (preamble :=
      refine { Hom := fun X Y => (X.1 ⟶ Y.1) × (X.2 ⟶ Y.2),
               id := fun X => (𝟙 X.1, 𝟙 X.2),
               comp := fun {X Y Z} f g => (f.1 ≫ g.1, f.2 ≫ g.2),
               id_comp := ?_, comp_id := ?_, assoc := ?_ })
    (C : Type u) (D : Type v) [hC : Category C] [hD : Category D] :
    Category (C × D) := by
  · intro X Y f
    apply Prod.ext
    · exact Category.id_comp f.1
    · exact Category.id_comp f.2
  · intro X Y f
    apply Prod.ext
    · exact Category.comp_id f.1
    · exact Category.comp_id f.2
  · intro W X Y Z f g h
    apply Prod.ext
    · exact Category.assoc f.1 g.1 h.1
    · exact Category.assoc f.2 g.2 h.2

NewTactic rfl rw dsimp unfold exact apply intro intros rintro constructor
  refine «exists» «have» «calc» symm subst rcases obtain cases ext funext assumption trivial
  change «show» rename_i «try» «repeat» all_goals «case»
NewTheorem
  Yoneda.Category.id_comp Yoneda.Category.comp_id Yoneda.Category.assoc
  Prod.ext Subtype.ext Yoneda.Iso.mk.injEq
  Eq.refl Eq.symm Eq.trans congrArg funext
  And.intro And.left And.right Iff.intro Exists.intro
NewDefinition
  Yoneda.CategoryStruct Yoneda.Category
  Yoneda.IsIso Yoneda.Iso Yoneda.Iso.inv Yoneda.SingleObj Yoneda.SingleObj.category
  Yoneda.Op Yoneda.Over Yoneda.Under
  Yoneda.postcomp Yoneda.precomp Function.Bijective Function.Injective Function.Surjective
TheoremTab "Categories"
