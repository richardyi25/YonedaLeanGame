import Game.World3Prelude

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w x

World "World3"
Level 1

Title "The identity natural transformation"

Introduction "
Prove the naturality square for the identity natural transformation.
"

Statement
    (preamble :=
      refine { app := fun X => 𝟙 (F.obj X),
               naturality := ?_ })
    {C : Type u} {D : Type v} [Category C] [Category D] (F : C ⥤ D) :
    NatTrans F F := by
  intro X Y f
  rw [Category.id_comp, Category.comp_id]

def Yoneda.NatTrans.id {C : Type u} {D : Type v} [Category C] [Category D]
    (F : C ⥤ D) : NatTrans F F where
  app X := 𝟙 (F.obj X)
  naturality {X Y} f := by
    rw [Category.id_comp, Category.comp_id]

@[simp] theorem Yoneda.NatTrans.id_app {C : Type u} {D : Type v} [Category C]
    [Category D] (F : C ⥤ D) (X : C) : (NatTrans.id F).app X = 𝟙 (F.obj X) := rfl

NewTactic «let»
NewTheorem Yoneda.NatTrans.ext Yoneda.NatTrans.id_app
NewDefinition Yoneda.NatTrans Yoneda.NatTrans.id
DisabledDefinition Yoneda.NatTrans.id
TheoremTab "Natural transformations"
