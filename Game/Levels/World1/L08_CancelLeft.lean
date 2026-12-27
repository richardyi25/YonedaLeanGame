import Game.Levels.World1.L07_IsIsoOfLROnly

Game "YonedaGame"

open Yoneda

universe u v w

World "World1"
Level 8

Title "Cancellation on the left of an isomorphism"

Introduction "
Proof that if `X ≅ Y` and `e.hom ≫ f = e.hom ≫ g`, then `f = g`.
"

Statement {C : Type u} [Category C] {X Y Z : C}
    (e : X ≅ Y) {f g : Y ⟶ Z} (h : e.hom ≫ f = e.hom ≫ g) : f = g := by
  have h' := congrArg (fun t => e.inv ≫ t) h
  rw [← Category.assoc, ← Category.assoc, e.inv_hom_id, Category.id_comp,
    Category.id_comp] at h'
  exact h'

theorem Yoneda.Iso.cancel_left {C : Type u} [Category C] {X Y Z : C}
    (e : X ≅ Y) {f g : Y ⟶ Z} (h : e.hom ≫ f = e.hom ≫ g) : f = g := by
  have h' := congrArg (fun t => e.inv ≫ t) h
  rw [← Category.assoc, ← Category.assoc, e.inv_hom_id, Category.id_comp,
    Category.id_comp] at h'
  exact h'

NewTheorem Yoneda.Iso.cancel_left
DisabledTheorem Yoneda.Iso.cancel_left
