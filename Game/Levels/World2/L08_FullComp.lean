import Game.Levels.World2.L07_IdFullAndFaithful

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World2"
Level 8

Title "A composite of full functors is full"

Introduction "
Prove that by composing full functors, you get another full functor.
"

Statement {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E] {F : C ⥤ D} {G : D ⥤ E}
    (hF : F.Full) (hG : G.Full) : (F ⋙ G).Full := by
  unfold Yoneda.Functor.Full at hF hG ⊢
  intro X Y g
  obtain ⟨d, hd⟩ := hG (X := F.obj X) (Y := F.obj Y) g
  obtain ⟨c, hc⟩ := hF (X := X) (Y := Y) d
  refine ⟨c, ?_⟩
  change G.map (F.map c) = g
  rw [hc, hd]

theorem Yoneda.Functor.full_comp {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E] {F : C ⥤ D} {G : D ⥤ E}
    (hF : F.Full) (hG : G.Full) : (F ⋙ G).Full := by
  unfold Yoneda.Functor.Full at hF hG ⊢
  intro X Y g
  obtain ⟨d, hd⟩ := hG (X := F.obj X) (Y := F.obj Y) g
  obtain ⟨c, hc⟩ := hF (X := X) (Y := Y) d
  refine ⟨c, ?_⟩
  change G.map (F.map c) = g
  rw [hc, hd]

NewTheorem Yoneda.Functor.full_comp
DisabledTheorem Yoneda.Functor.full_comp
