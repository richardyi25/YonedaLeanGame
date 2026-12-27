import Game.Levels.World3.L05_Hcomp

Game "YonedaGame"

open Yoneda

universe u v w x

World "World3"
Level 6

Title "Associativity of horizontal composition"

Introduction "
Prove that vertical composition is associative.
"

Statement
    {C : Type u} {D : Type v} [Category C] [Category D]
    {E : Type w} [Category E] {B : Type x} [Category B]
    {F G : C ⥤ D} {H K : D ⥤ E} {L M : E ⥤ B}
    (α : NatTrans F G) (β : NatTrans H K) (γ : NatTrans L M) :
    NatTrans.hcomp (NatTrans.hcomp α β) γ =
      NatTrans.hcomp α (NatTrans.hcomp β γ) := by
  apply NatTrans.ext
  intro X
  simp [NatTrans.hcomp, Category.assoc]

theorem Yoneda.NatTrans.hcomp_assoc {C : Type u} {D : Type v} [Category C]
    [Category D] {E : Type w} [Category E] {B : Type x} [Category B]
    {F G : C ⥤ D} {H K : D ⥤ E} {L M : E ⥤ B}
    (α : NatTrans F G) (β : NatTrans H K) (γ : NatTrans L M) :
    NatTrans.hcomp (NatTrans.hcomp α β) γ =
      NatTrans.hcomp α (NatTrans.hcomp β γ) := by
  apply NatTrans.ext
  intro X
  simp [NatTrans.hcomp, Category.assoc]

NewTheorem Yoneda.NatTrans.hcomp_assoc
DisabledTheorem Yoneda.NatTrans.hcomp_assoc
