import Game.Levels.World2.L09_FaithfulComp

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World2"
Level 10

Title "If a composite is faithful, then its first factor is faithful"

Introduction "
Prove that if `F ⋙ G` is faithful, then `F` must be faithful.
"

Statement {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E] {F : C ⥤ D} {G : D ⥤ E}
    (h : (F ⋙ G).Faithful) : F.Faithful := by
  unfold Yoneda.Functor.Faithful at h ⊢
  intro X Y f g hfg
  apply h
  change G.map (F.map f) = G.map (F.map g)
  rw [hfg]

theorem Yoneda.Functor.faithful_of_comp {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E] {F : C ⥤ D} {G : D ⥤ E}
    (h : (F ⋙ G).Faithful) : F.Faithful := by
  unfold Yoneda.Functor.Faithful at h ⊢
  intro X Y f g hfg
  apply h
  change G.map (F.map f) = G.map (F.map g)
  rw [hfg]

NewTheorem Yoneda.Functor.faithful_of_comp
DisabledTheorem Yoneda.Functor.faithful_of_comp
