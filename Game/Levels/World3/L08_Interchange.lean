import Game.Levels.World3.L07_HcompIdentity

Game "YonedaGame"

open Yoneda

universe u v w x

World "World3"
Level 8

Title "The interchange law"

Introduction "
$$
C \\,
\\begin{array}{c}
\\xrightarrow{\\hspace{0.75cm}F\\hspace{0.75cm}} \\\\ %
\\Downarrow\\ \\alpha \\\\ %
\\xrightarrow{\\hspace{0.75cm}G\\hspace{0.75cm}} \\\\ %
\\Downarrow\\ \\beta \\\\ %
\\underset{H}{\\xrightarrow{\\hspace{0.75cm}\\phantom{H}\\hspace{0.75cm}}}
\\end{array}
\\, D \\,
\\begin{array}{c}
\\xrightarrow{\\hspace{0.75cm}F'\\hspace{0.75cm}} \\\\ %
\\Downarrow\\ \\alpha' \\\\ %
\\xrightarrow{\\hspace{0.75cm}G'\\hspace{0.75cm}} \\\\ %
\\Downarrow\\ \\beta' \\\\ %
\\underset{H'}{\\xrightarrow{\\hspace{0.75cm}\\phantom{H'}\\hspace{0.75cm}}}
\\end{array}
\\, E
$$

Prove that composing vertically first then horizontally equals composing horizontally first then vertically, that is, `hcomp(vcomp(α,β), vcomp(α′,β′)) = vcomp(hcomp(α,α′), hcomp(β,β′))`
"

Statement
    {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E]
    {F G H : C ⥤ D} {F' G' H' : D ⥤ E}
    (α : NatTrans F G) (β : NatTrans G H)
    (α' : NatTrans F' G') (β' : NatTrans G' H') :
    NatTrans.hcomp (NatTrans.vcomp α β) (NatTrans.vcomp α' β') =
      NatTrans.vcomp (NatTrans.hcomp α α') (NatTrans.hcomp β β') := by
  apply NatTrans.ext
  intro X
  simp only [NatTrans.hcomp_app, NatTrans.vcomp_app, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (F'.map (β.app X)) (α'.app (H.obj X)) (β'.app (H.obj X))]
  rw [α'.naturality (β.app X)]
  simp only [Category.assoc]

theorem Yoneda.NatTrans.interchange {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E]
    {F G H : C ⥤ D} {F' G' H' : D ⥤ E}
    (α : NatTrans F G) (β : NatTrans G H)
    (α' : NatTrans F' G') (β' : NatTrans G' H') :
    NatTrans.hcomp (NatTrans.vcomp α β) (NatTrans.vcomp α' β') =
      NatTrans.vcomp (NatTrans.hcomp α α') (NatTrans.hcomp β β') := by
  apply NatTrans.ext
  intro X
  simp only [NatTrans.hcomp_app, NatTrans.vcomp_app, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (F'.map (β.app X)) (α'.app (H.obj X)) (β'.app (H.obj X))]
  rw [α'.naturality (β.app X)]
  simp only [Category.assoc]

NewTheorem Yoneda.NatTrans.interchange
DisabledTheorem Yoneda.NatTrans.interchange
