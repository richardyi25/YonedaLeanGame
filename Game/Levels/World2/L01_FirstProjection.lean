import Game.World2Prelude

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World2"
Level 1

Title "The first projection functor"

Introduction "
The first projection functor `C × D ⥤ C` sends `(X, Y)` to `X` and `(f, g)` to `f`. Show that it is in fact a functor.
"

/-- This one is kind of a freebie. By the way, you can use `rfl` to close out goals of the form `x = x`. You can also use `trivial` if the goal is `x = x`, `True`, and if there's a hypothesis that matches the goal exactly.
-/
@[reducible]
Statement
    (preamble :=
      refine { obj := fun X => X.1,
               map := fun f => f.1,
               map_id := ?_, map_comp := ?_ })
    (C : Type u) (D : Type v) [Category C] [Category D] :
    C × D ⥤ C := by
  · intro X
    trivial
  · intro X Y Z f g
    trivial

@[reducible] def Yoneda.Functor.fst (C : Type u) (D : Type v) [Category C] [Category D] :
    C × D ⥤ C where
  obj X := X.1
  map f := f.1
  map_id _ := by trivial
  map_comp _ _ := by trivial

NewDefinition
  Yoneda.Functor Yoneda.Functor.id Yoneda.Functor.op Yoneda.Functor.fst
  Yoneda.Comma Yoneda.Contravariant Yoneda.Presheaf
  Yoneda.Functor.Full Yoneda.Functor.Faithful
DisabledDefinition Yoneda.Functor.fst
NewTheorem
  Yoneda.type_id Yoneda.type_comp Yoneda.op_id_eq Yoneda.op_comp_eq
  Yoneda.prod_id_eq Yoneda.prod_comp_eq
  Yoneda.Functor.map_id Yoneda.Functor.map_comp
TheoremTab "Functors"

Conclusion "
By the way, you can type `⥤` with `\\func`. It probably won't come up though.
"
