import Game.Levels.World3.L11_NaturalityProd

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w x

World "World3"
Level 12

Title "The functor category [C, D]"

Introduction "
We now arrive at a very important category. Given categories `C` and `D`, there is a category whose objects are the functors from `C` to `D` and morhpisms are the natural transformations between thse functors. This is called the functor category of `C` and `D`, denoted by `[C, D]`.

Prove that this is in fact a category.
"

/-- In this category, composition of morphisms corresponds to one of the ways of composing natural transformations we've already seen. If you can identify this, you can directly reuse theorems from earlier levels.
-/
@[instance_reducible, instance]
Statement
    (preamble :=
      refine { Hom := fun F G => NatTrans F G,
               id := fun F => NatTrans.id F,
               comp := fun {F G H} α β => NatTrans.vcomp α β,
               id_comp := ?_, comp_id := ?_, assoc := ?_ })
    {C : Type u} {D : Type v} [Category C] [Category D] :
    Category (C ⥤ D) := by
  · intro F G α
    exact NatTrans.id_vcomp α
  · intro F G α
    exact NatTrans.vcomp_id α
  · intro F G H I α β γ
    exact NatTrans.vcomp_assoc α β γ

@[instance_reducible, instance]
instance Yoneda.functorCategory {C : Type u} {D : Type v} [Category C] [Category D] :
    Category (C ⥤ D) where
  Hom F G := NatTrans F G
  id F := NatTrans.id F
  comp α β := NatTrans.vcomp α β
  id_comp {F G} α := NatTrans.id_vcomp α
  comp_id {F G} α := NatTrans.vcomp_id α
  assoc {F G H I} α β γ := NatTrans.vcomp_assoc α β γ

@[simp] theorem Yoneda.natTrans_id_eq {C : Type u} {D : Type v} [Category C]
    [Category D] (F : C ⥤ D) :
    (𝟙 F : F ⟶ F) = NatTrans.id F := rfl

@[simp] theorem Yoneda.natTrans_vcomp_eq {C : Type u} {D : Type v} [Category C]
    [Category D] {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β : F ⟶ H) = NatTrans.vcomp α β := rfl

namespace Yoneda

/-- A natural isomorphism `F ≅ G`: an isomorphism in the functor category `[C, D]`. -/
abbrev NatIso {C : Type u} {D : Type v} [Category C] [Category D]
    (F G : C ⥤ D) := Iso F G

end Yoneda

NewTheorem Yoneda.natTrans_id_eq Yoneda.natTrans_vcomp_eq
NewDefinition Yoneda.functorCategory Yoneda.NatIso
DisabledDefinition Yoneda.functorCategory
