import Game.Levels.World2.L02_SecondProjection

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World2"
Level 3

Title "Composition of functors"

Introduction "
Prove that the composition of functors `F: C ⥤ D` and `G: D ⥤ E`, `comp F G: C ⥤ E`, is also a functor by proving that the two functor axioms are satisfied.
"

@[reducible]
Statement
    (preamble :=
      refine { obj := fun X => G.obj (F.obj X),
               map := fun f => G.map (F.map f),
               map_id := ?_, map_comp := ?_ })
    {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) : C ⥤ E := by
  · intro X
    rw [F.map_id, G.map_id]
  · intro X Y Z f g
    rw [F.map_comp, G.map_comp]

@[reducible] def Yoneda.Functor.comp {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) : C ⥤ E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by
    rw [F.map_id, G.map_id]
  map_comp f g := by
    rw [F.map_comp, G.map_comp]

infixr:80 " ⋙ " => Yoneda.Functor.comp

NewDefinition Yoneda.Functor.comp
DisabledDefinition Yoneda.Functor.comp

Conclusion "
From here on out, the `⋙` symbol (typed with `\\ggg`) will be used in place of `comp` to for the composition of functors. It is also left to right, i.e. `comp F G` = `F ⋙ G`. You can always use `unfold comp` to unfold this definition in later proofs.
"
