import Game.Levels.World3.L12_FunctorCategory

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w x

World "World3"
Level 13

Title "Components of a natural isomorphism"

Introduction "
Prove that the component maps of a natural isomorphism are isomorphisms.
"

Statement
    (preamble :=
      refine { hom := e.hom.app X,
               inv := e.inv.app X,
               hom_inv_id := ?_, inv_hom_id := ?_ })
    {C : Type u} {D : Type v} [Category C] [Category D] {F G : C ⥤ D}
    (e : F ≅ G) (X : C) : F.obj X ≅ G.obj X := by
  · have h := congrArg (fun (t : NatTrans F F) => t.app X) e.hom_inv_id
    simpa only [natTrans_vcomp_eq, NatTrans.vcomp_app, natTrans_id_eq,
      NatTrans.id_app] using h
  · have h := congrArg (fun (t : NatTrans G G) => t.app X) e.inv_hom_id
    simpa only [natTrans_vcomp_eq, NatTrans.vcomp_app, natTrans_id_eq,
      NatTrans.id_app] using h

def Yoneda.Iso.componentIso {C : Type u} {D : Type v} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) (X : C) : F.obj X ≅ G.obj X where
  hom := e.hom.app X
  inv := e.inv.app X
  hom_inv_id := by
    have h := congrArg (fun (t : NatTrans F F) => t.app X) e.hom_inv_id
    simpa only [natTrans_vcomp_eq, NatTrans.vcomp_app, natTrans_id_eq,
      NatTrans.id_app] using h
  inv_hom_id := by
    have h := congrArg (fun (t : NatTrans G G) => t.app X) e.inv_hom_id
    simpa only [natTrans_vcomp_eq, NatTrans.vcomp_app, natTrans_id_eq,
      NatTrans.id_app] using h

NewDefinition Yoneda.Iso.componentIso
DisabledDefinition Yoneda.Iso.componentIso
