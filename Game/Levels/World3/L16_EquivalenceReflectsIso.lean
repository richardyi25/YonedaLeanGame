import Game.Levels.World3.L15_NatIsoComponents

Game "YonedaGame"

open Yoneda

universe u v w x

World "World3"
Level 16

Title "Equivalences reflect isomorphisms"

Introduction "
We often consider two things (e.g. groups) the same if they are isomorphic. This lets us talk about \"the\" thing, up to isomorphism. What is this for categories?

We say that categories `C` and `D` are isomorphic if there exist functors `F: C ⥤ D` and `G: C ⥤ D` such that `F ⋙ G = 𝟙 C` and `G ⋙ F = 𝟙 D`. This definition turns out to be not very useful because it is too strict.

If instead `F ⋙ G` is naturally isomorphic with `𝟙 C` and `G ⋙ F` is naturally isomorphic with `𝟙 D`, we call these categories equivalent, denoted with `C ≃ D`. This is the category-theoretic notion of sameness among categories.

Prove that equivalences reflect isomorphisms.
"

Statement
    {C : Type u} {D : Type v} [Category C] [Category D]
    (E : Equivalence C D) {X Y : C} (f : X ⟶ Y) (h : IsIso (E.functor.map f)) :
    IsIso f := by
  rcases h with ⟨invF, h1, h2⟩
  have hmap : IsIso (E.inverse.map (E.functor.map f)) := by
    refine ⟨E.inverse.map invF, ?_, ?_⟩
    · rw [← E.inverse.map_comp, h1, E.inverse.map_id]
    · rw [← E.inverse.map_comp, h2, E.inverse.map_id]
  let ηX := Iso.componentIso E.unitIso X
  let ηY := Iso.componentIso E.unitIso Y
  have hηX : IsIso ηX.hom := ⟨ηX.inv, ηX.hom_inv_id, ηX.inv_hom_id⟩
  have hηY : IsIso ηY.inv := ⟨ηY.hom, ηY.inv_hom_id, ηY.hom_inv_id⟩
  have hnat : f ≫ ηY.hom = ηX.hom ≫ E.inverse.map (E.functor.map f) :=
    E.unitIso.hom.naturality f
  have hdecomp : f = ηX.hom ≫ E.inverse.map (E.functor.map f) ≫ ηY.inv := by
    calc
      f = f ≫ 𝟙 Y := by rw [Category.comp_id]
      _ = f ≫ (ηY.hom ≫ ηY.inv) := by rw [ηY.hom_inv_id]
      _ = (f ≫ ηY.hom) ≫ ηY.inv := by rw [Category.assoc]
      _ = (ηX.hom ≫ E.inverse.map (E.functor.map f)) ≫ ηY.inv := by rw [hnat]
      _ = ηX.hom ≫ E.inverse.map (E.functor.map f) ≫ ηY.inv := by rw [Category.assoc]
  rw [hdecomp]
  exact IsIso.comp hηX (IsIso.comp hmap hηY)

theorem Yoneda.Equivalence.reflects_iso {C : Type u} {D : Type v}
    [Category C] [Category D]
    (E : Equivalence C D) {X Y : C} (f : X ⟶ Y) (h : IsIso (E.functor.map f)) :
    IsIso f := by
  rcases h with ⟨invF, h1, h2⟩
  have hmap : IsIso (E.inverse.map (E.functor.map f)) := by
    refine ⟨E.inverse.map invF, ?_, ?_⟩
    · rw [← E.inverse.map_comp, h1, E.inverse.map_id]
    · rw [← E.inverse.map_comp, h2, E.inverse.map_id]
  let ηX := Iso.componentIso E.unitIso X
  let ηY := Iso.componentIso E.unitIso Y
  have hηX : IsIso ηX.hom := ⟨ηX.inv, ηX.hom_inv_id, ηX.inv_hom_id⟩
  have hηY : IsIso ηY.inv := ⟨ηY.hom, ηY.inv_hom_id, ηY.hom_inv_id⟩
  have hnat : f ≫ ηY.hom = ηX.hom ≫ E.inverse.map (E.functor.map f) :=
    E.unitIso.hom.naturality f
  have hdecomp : f = ηX.hom ≫ E.inverse.map (E.functor.map f) ≫ ηY.inv := by
    calc
      f = f ≫ 𝟙 Y := by rw [Category.comp_id]
      _ = f ≫ (ηY.hom ≫ ηY.inv) := by rw [ηY.hom_inv_id]
      _ = (f ≫ ηY.hom) ≫ ηY.inv := by rw [Category.assoc]
      _ = (ηX.hom ≫ E.inverse.map (E.functor.map f)) ≫ ηY.inv := by rw [hnat]
      _ = ηX.hom ≫ E.inverse.map (E.functor.map f) ≫ ηY.inv := by rw [Category.assoc]
  rw [hdecomp]
  exact IsIso.comp hηX (IsIso.comp hmap hηY)

NewTheorem Yoneda.Equivalence.reflects_iso
DisabledTheorem Yoneda.Equivalence.reflects_iso
