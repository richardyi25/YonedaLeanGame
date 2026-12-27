import Game.Levels.World3.L04_VcompIdentity

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w x

World "World3"
Level 5

Title "Horizontal composition of natural transformations"

Introduction "
For functors `F` and `G` from categories `C` to `D`, functors `H` and `K` from categories `D` to `E`, the horizontal composition of natural transformations `α` from `F` to `G` and `β` from `H` to `K` is defined by the family of maps component-wise with `H.map (α.app X) ≫ β.app (G.obj X)`.

$$
C \\,
\\begin{array}{c}
\\xrightarrow{\\hspace{0.75cm}F\\hspace{0.75cm}} \\\\ %
\\Downarrow\\ \\alpha \\\\ %
\\underset{G}{\\xrightarrow{\\hspace{0.75cm}\\phantom{G}\\hspace{0.75cm}}}
\\end{array}
\\, D \\,
\\begin{array}{c}
\\xrightarrow{\\hspace{0.75cm}H\\hspace{0.75cm}} \\\\ %
\\Downarrow\\ \\beta \\\\ %
\\underset{K}{\\xrightarrow{\\hspace{0.75cm}\\phantom{K}\\hspace{0.75cm}}}
\\end{array}
\\, E
$$

Prove that the naturality square for horizontal composition holds.
"

Statement
    (preamble :=
      refine { app := fun X => H.map (α.app X) ≫ β.app (G.obj X),
               naturality := ?_ })
    {C : Type u} {D : Type v} [Category C] [Category D]
    {E : Type w} [Category E] {F G : C ⥤ D} {H K : D ⥤ E}
    (α : NatTrans F G) (β : NatTrans H K) :
    NatTrans (F ⋙ H) (G ⋙ K) := by
  intro X Y f
  change H.map (F.map f) ≫ (H.map (α.app Y) ≫ β.app (G.obj Y))
      = (H.map (α.app X) ≫ β.app (G.obj X)) ≫ K.map (G.map f)
  calc
    H.map (F.map f) ≫ (H.map (α.app Y) ≫ β.app (G.obj Y))
        = (H.map (F.map f) ≫ H.map (α.app Y)) ≫ β.app (G.obj Y) := by
            rw [← Category.assoc]
    _ = H.map (F.map f ≫ α.app Y) ≫ β.app (G.obj Y) := by
            rw [H.map_comp]
    _ = H.map (α.app X ≫ G.map f) ≫ β.app (G.obj Y) := by
            rw [α.naturality f]
    _ = (H.map (α.app X) ≫ H.map (G.map f)) ≫ β.app (G.obj Y) := by
            rw [H.map_comp]
    _ = H.map (α.app X) ≫ (H.map (G.map f) ≫ β.app (G.obj Y)) := by
            rw [Category.assoc]
    _ = H.map (α.app X) ≫ (β.app (G.obj X) ≫ K.map (G.map f)) := by
            rw [β.naturality (G.map f)]
    _ = (H.map (α.app X) ≫ β.app (G.obj X)) ≫ K.map (G.map f) := by
            rw [← Category.assoc]

def Yoneda.NatTrans.hcomp {C : Type u} {D : Type v} [Category C] [Category D]
    {E : Type w} [Category E] {F G : C ⥤ D} {H K : D ⥤ E}
    (α : NatTrans F G) (β : NatTrans H K) : NatTrans (F ⋙ H) (G ⋙ K) where
  app X := H.map (α.app X) ≫ β.app (G.obj X)
  naturality {X Y} f := by
    change H.map (F.map f) ≫ (H.map (α.app Y) ≫ β.app (G.obj Y))
      = (H.map (α.app X) ≫ β.app (G.obj X)) ≫ K.map (G.map f)
    calc
      H.map (F.map f) ≫ (H.map (α.app Y) ≫ β.app (G.obj Y))
          = (H.map (F.map f) ≫ H.map (α.app Y)) ≫ β.app (G.obj Y) := by
              rw [← Category.assoc]
      _ = H.map (F.map f ≫ α.app Y) ≫ β.app (G.obj Y) := by
              rw [H.map_comp]
      _ = H.map (α.app X ≫ G.map f) ≫ β.app (G.obj Y) := by
              rw [α.naturality f]
      _ = (H.map (α.app X) ≫ H.map (G.map f)) ≫ β.app (G.obj Y) := by
              rw [H.map_comp]
      _ = H.map (α.app X) ≫ (H.map (G.map f) ≫ β.app (G.obj Y)) := by
              rw [Category.assoc]
      _ = H.map (α.app X) ≫ (β.app (G.obj X) ≫ K.map (G.map f)) := by
              rw [β.naturality (G.map f)]
      _ = (H.map (α.app X) ≫ β.app (G.obj X)) ≫ K.map (G.map f) := by
              rw [← Category.assoc]

@[simp] theorem Yoneda.NatTrans.hcomp_app {C : Type u} {D : Type v} [Category C]
    [Category D] {E : Type w} [Category E] {F G : C ⥤ D} {H K : D ⥤ E}
    (α : NatTrans F G) (β : NatTrans H K) (X : C) :
    (NatTrans.hcomp α β).app X = H.map (α.app X) ≫ β.app (G.obj X) := rfl

NewTheorem Yoneda.NatTrans.hcomp_app
NewDefinition Yoneda.NatTrans.hcomp
DisabledDefinition Yoneda.NatTrans.hcomp
