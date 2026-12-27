import Game.Levels.World3.L02_NatTransVcomp

Game "YonedaGame"

open Yoneda

universe u v w x

World "World3"
Level 3

Title "Associativity of vertical composition"

Introduction "
Prove that vertical composition is associative.
"

Statement
    {C : Type u} {D : Type v} [Category C] [Category D]
    {F G H I : C ⥤ D} (α : NatTrans F G) (β : NatTrans G H)
    (γ : NatTrans H I) :
    NatTrans.vcomp (NatTrans.vcomp α β) γ =
      NatTrans.vcomp α (NatTrans.vcomp β γ) := by
  apply NatTrans.ext
  intro X
  simp [NatTrans.vcomp, Category.assoc]

theorem Yoneda.NatTrans.vcomp_assoc {C : Type u} {D : Type v} [Category C]
    [Category D] {F G H I : C ⥤ D} (α : NatTrans F G) (β : NatTrans G H)
    (γ : NatTrans H I) :
    NatTrans.vcomp (NatTrans.vcomp α β) γ =
      NatTrans.vcomp α (NatTrans.vcomp β γ) := by
  apply NatTrans.ext
  intro X
  simp [NatTrans.vcomp, Category.assoc]

NewTheorem Yoneda.NatTrans.vcomp_assoc
DisabledTheorem Yoneda.NatTrans.vcomp_assoc
