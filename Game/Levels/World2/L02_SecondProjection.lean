import Game.Levels.World2.L01_FirstProjection

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World2"
Level 2

Title "The second projection functor"

Introduction "
The second projection functor `C × D ⥤ D` sends `(X, Y)` to `Y` and `(f, g)` to `g`. Show that it is in fact a functor.
"

@[reducible]
Statement
    (preamble :=
      refine { obj := fun X => X.2,
               map := fun f => f.2,
               map_id := ?_, map_comp := ?_ })
    (C : Type u) (D : Type v) [Category C] [Category D] :
    C × D ⥤ D := by
  · intro X
    trivial
  · intro X Y Z f g
    trivial

@[reducible] def Yoneda.Functor.snd (C : Type u) (D : Type v) [Category C] [Category D] :
    C × D ⥤ D where
  obj X := X.2
  map f := f.2
  map_id _ := by trivial
  map_comp _ _ := by trivial

NewDefinition Yoneda.Functor.snd
DisabledDefinition Yoneda.Functor.snd
