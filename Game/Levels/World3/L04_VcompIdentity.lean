import Game.Levels.World3.L03_VcompAssoc

Game "YonedaGame"

open Yoneda

universe u v w x

World "World3"
Level 4

Title "Identity laws for vertical composition"

Introduction "
Prove that the identity natural transformation behaves like an identity in vertical composition.
"

Statement
    {C : Type u} {D : Type v} [Category C] [Category D]
    {F G : C ⥤ D} (α : NatTrans F G) :
    NatTrans.vcomp (NatTrans.id F) α = α ∧
      NatTrans.vcomp α (NatTrans.id G) = α := by
  constructor
  · apply NatTrans.ext
    intro X
    simp
  · apply NatTrans.ext
    intro X
    simp

theorem Yoneda.NatTrans.id_vcomp {C : Type u} {D : Type v} [Category C] [Category D]
    {F G : C ⥤ D} (α : NatTrans F G) :
    NatTrans.vcomp (NatTrans.id F) α = α := by
  apply NatTrans.ext
  intro X
  simp

theorem Yoneda.NatTrans.vcomp_id {C : Type u} {D : Type v} [Category C] [Category D]
    {F G : C ⥤ D} (α : NatTrans F G) :
    NatTrans.vcomp α (NatTrans.id G) = α := by
  apply NatTrans.ext
  intro X
  simp

NewTheorem Yoneda.NatTrans.id_vcomp Yoneda.NatTrans.vcomp_id
DisabledTheorem Yoneda.NatTrans.id_vcomp Yoneda.NatTrans.vcomp_id
