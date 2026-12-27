import Game.Levels.World2.L05_CommaCategory

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World2"
Level 6

Title "Functors preserve isomorphisms"

Introduction "
Prove that functors `F: C ⥤ D` map isomorphisms in `C` to isomorphisms in `D`.
"

Statement
    (preamble :=
      refine { hom := F.map e.hom, inv := F.map e.inv,
               hom_inv_id := ?_, inv_hom_id := ?_ })
    {C : Type u} {D : Type v} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (e : X ≅ Y) :
    F.obj X ≅ F.obj Y := by
  · rw [← F.map_comp]
    rw [e.hom_inv_id]
    rw [F.map_id]
  · rw [← F.map_comp]
    rw [e.inv_hom_id]
    rw [F.map_id]

def Yoneda.Functor.mapIso {C : Type u} {D : Type v} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (e : X ≅ Y) : F.obj X ≅ F.obj Y where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv_id := by
    rw [← F.map_comp]
    rw [e.hom_inv_id]
    rw [F.map_id]
  inv_hom_id := by
    rw [← F.map_comp]
    rw [e.inv_hom_id]
    rw [F.map_id]

NewDefinition Yoneda.Functor.mapIso
DisabledDefinition Yoneda.Functor.mapIso
