import Game.Levels.World3.L14_NaturalityPointwiseInverse

Game "YonedaGame"

open Yoneda

universe u v w x

World "World3"
Level 15

Title "A natural transformation is a natural isomorphism iff all components are"

Introduction "
Prove that a natural transformation is a natural isomorphism if and only if all of its components (which are each morphisms) are all isomorphisms.
"

/-- - If you have a hypothesis `h` of the form `∃ g : (P g)`, where `P` is the proposition `g` satisfies, you can use `h.choose` to get such a `g` and `h.choose_spec` to get a proof that `g` satisfies `P`.
- If we instead have a hypothesis of the form `∀ (x : S), ∃ g : (P g)`, we can use `fun x => (h x).choose` to get a function that takes in `x` and gives such a `g` and `fun x => (h x).choose_spec` to get `∀ (x : S), (P (h x).choose)`, a proof that the choice satisfies `P` for all `x : S`
- At some point during the proof, you will have to supply a natural transformation. To supply the mapping and prove the naturality as an additional goal, you can use `NatTrans.mk mapping ?_`
- Make sure to use the `naturality_of_pointwise_inverse` theorem from the last level if you want to avoid duplicating your work! You should have ended up with a hypothesis of the form `∀ (X : C), α.app X ≫ ⋯.choose = 𝟙(F.obj X) ∧ ⋯.choose ≫ α.app X = 𝟙(G.obj X)`. This will automatically be inferred by lean as `∀ X, α.app X ≫ g X = 𝟙 (F.obj X) ∧ g X ≫ α.app X = 𝟙 (G.obj X)` for the purposes of being able to use `NatTrans.naturality_of_pointwise_inverse`
-/
Statement
    {C : Type u} {D : Type v} [Category C] [Category D]
    {F G : C ⥤ D} (α : NatTrans F G) :
    IsIso (C := C ⥤ D) α ↔ ∀ X, IsIso (α.app X) := by
  constructor
  · rintro ⟨β, hβ1, hβ2⟩ X
    refine ⟨β.app X, ?_, ?_⟩
    · have h : (NatTrans.vcomp α β).app X = (NatTrans.id F).app X :=
        congrArg (fun t : NatTrans F F => t.app X) hβ1
      simpa only [NatTrans.vcomp_app, NatTrans.id_app] using h
    · have h : (NatTrans.vcomp β α).app X = (NatTrans.id G).app X :=
        congrArg (fun t : NatTrans G G => t.app X) hβ2
      simpa only [NatTrans.vcomp_app, NatTrans.id_app] using h
  · intro h
    let g : (X : C) → (G.obj X ⟶ F.obj X) := fun X => (h X).choose
    have hg : ∀ X, α.app X ≫ g X = 𝟙 (F.obj X) ∧ g X ≫ α.app X = 𝟙 (G.obj X) :=
      fun X => (h X).choose_spec
    let β : NatTrans G F :=
      { app := g
        naturality := by
          intro X Y f
          exact NatTrans.naturality_of_pointwise_inverse α g hg f }
    exact ⟨β, by apply NatTrans.ext; intro X; exact (hg X).1,
      by apply NatTrans.ext; intro X; exact (hg X).2⟩

theorem Yoneda.isIso_natTrans_iff_components {C : Type u} {D : Type v}
    [Category C] [Category D]
    {F G : C ⥤ D} (α : NatTrans F G) :
    IsIso (C := C ⥤ D) α ↔ ∀ X, IsIso (α.app X) := by
  constructor
  · rintro ⟨β, hβ1, hβ2⟩ X
    refine ⟨β.app X, ?_, ?_⟩
    · have h : (NatTrans.vcomp α β).app X = (NatTrans.id F).app X :=
        congrArg (fun t : NatTrans F F => t.app X) hβ1
      simpa only [NatTrans.vcomp_app, NatTrans.id_app] using h
    · have h : (NatTrans.vcomp β α).app X = (NatTrans.id G).app X :=
        congrArg (fun t : NatTrans G G => t.app X) hβ2
      simpa only [NatTrans.vcomp_app, NatTrans.id_app] using h
  · intro h
    let g : (X : C) → (G.obj X ⟶ F.obj X) := fun X => (h X).choose
    have hg : ∀ X, α.app X ≫ g X = 𝟙 (F.obj X) ∧ g X ≫ α.app X = 𝟙 (G.obj X) :=
      fun X => (h X).choose_spec
    let β : NatTrans G F :=
      { app := g
        naturality := by
          intro X Y f
          exact NatTrans.naturality_of_pointwise_inverse α g hg f }
    exact ⟨β, by apply NatTrans.ext; intro X; exact (hg X).1,
      by apply NatTrans.ext; intro X; exact (hg X).2⟩

NewTheorem Yoneda.isIso_natTrans_iff_components
DisabledTheorem Yoneda.isIso_natTrans_iff_components

namespace Yoneda

namespace Iso

/-- The inverse isomorphism. -/
def symm {C : Type u} [Category C] {X Y : C} (e : X ≅ Y) : Y ≅ X where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- Choose an isomorphism from a `Nonempty` proof. -/
noncomputable def ofNonempty {C : Type u} [Category C] {X Y : C}
    (h : Nonempty (X ≅ Y)) : X ≅ Y :=
  Classical.choice h

end Iso

/-- An equivalence of categories: functors `F : C ⥤ D`, `G : D ⥤ C` and natural
isomorphisms `𝟙 D ≅ G ⋙ F` and `F ⋙ G ≅ 𝟙 C`. -/
structure Equivalence (C : Type u) (D : Type v) [Category C] [Category D] where
  functor : C ⥤ D
  inverse : D ⥤ C
  unitIso : NatIso (Functor.id C) (functor ⋙ inverse)
  counitIso : NatIso (inverse ⋙ functor) (Functor.id D)

/-- A functor is essentially surjective on objects when every object `Y` of
the target is isomorphic to some `F.obj X`. -/
def Functor.EssSurj {C : Type u} {D : Type v} [Category C] [Category D]
    (F : C ⥤ D) : Prop :=
  ∀ Y : D, ∃ X : C, Nonempty (F.obj X ≅ Y)

end Yoneda

NewDefinition
  Yoneda.Iso.symm Yoneda.Iso.ofNonempty Yoneda.Equivalence Yoneda.Functor.EssSurj
