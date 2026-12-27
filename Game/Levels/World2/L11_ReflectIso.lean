import Game.Levels.World2.L10_FaithfulOfComp

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World2"
Level 11

Title "Fully faithful functors reflect isomorphisms"

Introduction "
We earlier proved that functors preserve isomorphisms, though it may not be the case that if `F.map f` is
an isomorphism, `f` must also be one. However, this is true for fully faithful functors. Prove this.
"

Statement {C : Type u} {D : Type v} [Category C] [Category D] {F : C ⥤ D}
    (hFull : F.Full) (hFaith : F.Faithful) {X Y : C} (f : X ⟶ Y) (h : IsIso (F.map f)) :
    IsIso f := by
  unfold Functor.Full at hFull
  unfold Functor.Faithful at hFaith
  rcases h with ⟨Fg, h1, h2⟩
  unfold IsIso
  obtain ⟨g, hg⟩ := hFull Fg
  refine ⟨g, ?_, ?_⟩
  · apply hFaith
    rw [F.map_comp, hg, h1, F.map_id]
  · apply hFaith
    rw [F.map_comp, hg, h2, F.map_id]

theorem Yoneda.reflects_iso {C : Type u} {D : Type v} [Category C] [Category D] {F : C ⥤ D}
    (hFull : F.Full) (hFaith : F.Faithful) {X Y : C} (f : X ⟶ Y) (h : IsIso (F.map f)) :
    IsIso f := by
  unfold Functor.Full at hFull
  unfold Functor.Faithful at hFaith
  rcases h with ⟨Fg, h1, h2⟩
  unfold IsIso
  obtain ⟨g, hg⟩ := hFull Fg
  refine ⟨g, ?_, ?_⟩
  · apply hFaith
    rw [F.map_comp, hg, h1, F.map_id]
  · apply hFaith
    rw [F.map_comp, hg, h2, F.map_id]

NewTheorem Yoneda.reflects_iso
DisabledTheorem Yoneda.reflects_iso
