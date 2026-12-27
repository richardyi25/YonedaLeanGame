import Game.Levels.World1.L01_ProductCategory

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World1"
Level 2

Title "The dual category Cᵒᵖ"

Introduction "
All categories `C` gives rise to another category `Cᵒᵖ` whose objects are the same but morphisms are the reversed arrows, there is a morphism `X ⟶ Y` in `C` if and only if there is a morphism `Y ⟶ X` in  `Cᵒᵖ`.

Prove that this is a category by showing it follows the three axioms.
"

/-- One or more of these Lean facts may be useful:
- `symm` turns a goal of type `a = b` to `b = a`
- If `theorem` is a theorem of type `a = b`, `rw [theorem]` turns statements in the goal matching `a` into `b` and `rw [← theorem]` turns statements in the goal matching `b` into `a`. You can type `←` with `\l`
-/
@[instance_reducible, instance]
Statement
    (preamble :=
      refine { Hom := fun X Y => Y.obj ⟶ X.obj,
               id := fun X => 𝟙 X.obj,
               comp := fun {X Y Z} f g => g ≫ f,
               id_comp := ?_, comp_id := ?_, assoc := ?_ })
    (C : Type u) [hC : Category C] :
    Category Cᵒᵖ := by
  · intro X Y f
    exact Category.comp_id f
  · intro X Y f
    exact Category.id_comp f
  · intro W X Y Z f g h
    symm
    exact Category.assoc h g f

Conclusion "
There's a duality between `C` and `Cᵒᵖ` in the sense that `(Cᵒᵖ)ᵒᵖ` is the same category as `C`, but more importantly, any theorem we prove about categories, we get a second dual theorem proven for free by applying it to `Cᵒᵖ`.
"
