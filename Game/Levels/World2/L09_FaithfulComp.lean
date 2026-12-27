import Game.Levels.World2.L08_FullComp

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World2"
Level 9

Title "A composite of faithful functors is faithful"

Introduction "
Prove that by composing faithful functors, you get another faithful functor.
"

Statement {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E] {F : C ⥤ D} {G : D ⥤ E}
    (hF : F.Faithful) (hG : G.Faithful) : (F ⋙ G).Faithful := by
  unfold Yoneda.Functor.Faithful at hF hG ⊢
  intro X Y f g h
  exact hF (hG h)

theorem Yoneda.Functor.faithful_comp {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E] {F : C ⥤ D} {G : D ⥤ E}
    (hF : F.Faithful) (hG : G.Faithful) : (F ⋙ G).Faithful := by
  unfold Yoneda.Functor.Faithful at hF hG ⊢
  intro X Y f g h
  exact hF (hG h)

NewTheorem Yoneda.Functor.faithful_comp
DisabledTheorem Yoneda.Functor.faithful_comp
