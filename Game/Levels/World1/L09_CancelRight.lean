import Game.Levels.World1.L08_CancelLeft

Game "YonedaGame"

open Yoneda

universe u v w

World "World1"
Level 9

Title "Cancellation on the right of an isomorphism"

Introduction "
Prove that if `X ≅ Y` and `f ≫ e.hom = g ≫ e.hom`, then `f = g`.
"

Statement {C : Type u} [Category C] {X Y Z : C}
    (e : Y ≅ Z) {f g : X ⟶ Y} (h : f ≫ e.hom = g ≫ e.hom) : f = g := by
  have h' := congrArg (fun t => t ≫ e.inv) h
  rw [Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id,
    Category.comp_id] at h'
  exact h'

theorem Yoneda.Iso.cancel_right {C : Type u} [Category C] {X Y Z : C}
    (e : Y ≅ Z) {f g : X ⟶ Y} (h : f ≫ e.hom = g ≫ e.hom) : f = g := by
  have h' := congrArg (fun t => t ≫ e.inv) h
  rw [Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id,
    Category.comp_id] at h'
  exact h'

NewTheorem Yoneda.Iso.cancel_right
DisabledTheorem Yoneda.Iso.cancel_right
