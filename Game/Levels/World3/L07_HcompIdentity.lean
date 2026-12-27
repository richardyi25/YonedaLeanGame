import Game.Levels.World3.L06_HcompAssoc

Game "YonedaGame"

open Yoneda

universe u v w x

World "World3"
Level 7

Title "Identity laws for horizontal composition"

Introduction "
Prove that the identity natural transformation behaves like an identity in horizontal composition.
"

Statement
    {C : Type u} {D : Type v} [Category C] [Category D]
    {F G : C ⥤ D} (α : NatTrans F G) :
    NatTrans.hcomp (NatTrans.id (Functor.id C)) α = α ∧
      NatTrans.hcomp α (NatTrans.id (Functor.id D)) = α := by
  constructor
  · apply NatTrans.ext
    intro X
    simp [NatTrans.hcomp]
  · apply NatTrans.ext
    intro X
    simp [NatTrans.hcomp]

theorem Yoneda.NatTrans.id_hcomp {C : Type u} {D : Type v} [Category C] [Category D]
    {F G : C ⥤ D} (α : NatTrans F G) :
    NatTrans.hcomp (NatTrans.id (Functor.id C)) α = α := by
  apply NatTrans.ext
  intro X
  simp [NatTrans.hcomp]

theorem Yoneda.NatTrans.hcomp_id {C : Type u} {D : Type v} [Category C] [Category D]
    {F G : C ⥤ D} (α : NatTrans F G) :
    NatTrans.hcomp α (NatTrans.id (Functor.id D)) = α := by
  apply NatTrans.ext
  intro X
  simp [NatTrans.hcomp]

NewTheorem Yoneda.NatTrans.id_hcomp Yoneda.NatTrans.hcomp_id
DisabledTheorem Yoneda.NatTrans.id_hcomp Yoneda.NatTrans.hcomp_id
