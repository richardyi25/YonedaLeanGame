import Game.Levels.World3.L16_EquivalenceReflectsIso

Game "YonedaGame"

open Yoneda

universe u v w x

World "World3"
Level 17

Title "Equivalence iff fully faithful and essentially surjective"

Introduction "
A fully faithful functor `F: C ⥤ D` has some of the desirable properties of a functor for equivalence, but since (as discussed in World 2) it says nothing about which objects in `D` will even get mapped to by `F`, it's not enough for equivalence.

We call a functor `F` \"essentially surjective\" if for each object `Y` in `D`, there exists an `X` in `C` such that `F` sends `C` to an object isomorphic to `Y`, not necessarily `Y` itself.

Prove that a functor yields an equivalence if and only if it is fully faithful and essentially surjective.

...why do I hear boss music?
"

/-- This level is much more challenging than the ones we've seen so far. Take your time, and take breaks as needed.
-/
Statement
    {C : Type u} {D : Type v} [Category C] [Category D]
    (F : C ⥤ D) :
    (∃ E : Equivalence C D, E.functor = F) ↔
    Functor.Full F ∧ Functor.Faithful F ∧ Functor.EssSurj F := by
  constructor
  · rintro ⟨E, rfl⟩
    let F := E.functor
    let G := E.inverse
    let η := E.unitIso
    let ε := E.counitIso
    have unit_nat : ∀ {X Y : C} (f : X ⟶ Y),
        G.map (F.map f) = η.inv.app X ≫ f ≫ η.hom.app Y := by
      intro X Y f
      have h : η.hom.app X ≫ G.map (F.map f) = f ≫ η.hom.app Y := by
        have hh := (η.hom).naturality f
        change f ≫ η.hom.app Y = η.hom.app X ≫ G.map (F.map f) at hh
        exact hh.symm
      have hX : η.inv.app X ≫ η.hom.app X = 𝟙 (G.obj (F.obj X)) :=
        (Iso.componentIso η X).inv_hom_id
      calc G.map (F.map f)
          = (η.inv.app X ≫ η.hom.app X) ≫ G.map (F.map f) := by
              rw [hX, Category.id_comp]
        _ = η.inv.app X ≫ (η.hom.app X ≫ G.map (F.map f)) := by
              rw [Category.assoc]
        _ = η.inv.app X ≫ (f ≫ η.hom.app Y) := by rw [h]
        _ = η.inv.app X ≫ f ≫ η.hom.app Y := rfl
    refine ⟨?_, ?_, ?_⟩
    · intro X Y g
      let f₀ : X ⟶ Y := η.hom.app X ≫ G.map g ≫ η.inv.app Y
      refine ⟨f₀, ?_⟩
      have hG : G.map (F.map f₀) = G.map g := by
        rw [unit_nat f₀]
        dsimp only [f₀]
        have hX : η.inv.app X ≫ η.hom.app X = 𝟙 (G.obj (F.obj X)) :=
          (Iso.componentIso η X).inv_hom_id
        have hY : η.inv.app Y ≫ η.hom.app Y = 𝟙 (G.obj (F.obj Y)) :=
          (Iso.componentIso η Y).inv_hom_id
        simp only [Category.assoc]
        rw [← Category.assoc (η.inv.app X) (η.hom.app X), hX, Category.id_comp]
        rw [hY, Category.comp_id]
      have hG' : F.map (G.map (F.map f₀)) = F.map (G.map g) := by rw [hG]
      have hεf : F.map (G.map (F.map f₀)) ≫ ε.hom.app (F.obj Y)
          = ε.hom.app (F.obj X) ≫ F.map f₀ := by
        have hh := (ε.hom).naturality (F.map f₀)
        change F.map (G.map (F.map f₀)) ≫ ε.hom.app (F.obj Y)
          = ε.hom.app (F.obj X) ≫ F.map f₀ at hh
        exact hh
      have hεg : F.map (G.map g) ≫ ε.hom.app (F.obj Y)
          = ε.hom.app (F.obj X) ≫ g := by
        have hh := (ε.hom).naturality g
        change F.map (G.map g) ≫ ε.hom.app (F.obj Y)
          = ε.hom.app (F.obj X) ≫ g at hh
        exact hh
      have heq : ε.hom.app (F.obj X) ≫ F.map f₀ = ε.hom.app (F.obj X) ≫ g := by
        rw [← hεf, hG', hεg]
      exact Iso.cancel_left (Iso.componentIso ε (F.obj X)) heq
    · intro X Y f g hf
      have h1 : G.map (F.map f) = η.inv.app X ≫ f ≫ η.hom.app Y := unit_nat f
      have h2 : G.map (F.map g) = η.inv.app X ≫ g ≫ η.hom.app Y := unit_nat g
      have h3 : η.inv.app X ≫ (f ≫ η.hom.app Y) = η.inv.app X ≫ (g ≫ η.hom.app Y) := by
        rw [← h1, hf, h2]
      have h4 : f ≫ η.hom.app Y = g ≫ η.hom.app Y :=
        Iso.cancel_left (Iso.componentIso η X).symm h3
      exact Iso.cancel_right (Iso.componentIso η Y) h4
    · intro Y
      exact ⟨G.obj Y, ⟨Iso.componentIso ε Y⟩⟩
  · rintro ⟨hFull, hFaith, hEss⟩
    let Gobj : D → C := fun Y => (hEss Y).choose
    let e : (Y : D) → F.obj (Gobj Y) ≅ Y :=
      fun Y => Iso.ofNonempty (hEss Y).choose_spec
    let Gmap : {Y Z : D} → (Y ⟶ Z) → (Gobj Y ⟶ Gobj Z) :=
      fun {Y Z} g => (hFull (X := Gobj Y) (Y := Gobj Z)
        ((e Y).hom ≫ g ≫ (e Z).inv)).choose
    have Gmap_spec : ∀ {Y Z : D} (g : Y ⟶ Z),
        F.map (Gmap g) = (e Y).hom ≫ g ≫ (e Z).inv :=
      fun {Y Z} g => (hFull (X := Gobj Y) (Y := Gobj Z)
        ((e Y).hom ≫ g ≫ (e Z).inv)).choose_spec
    have map_id_G : ∀ Y, Gmap (𝟙 Y) = 𝟙 (Gobj Y) := by
      intro Y
      apply hFaith
      rw [F.map_id, Gmap_spec]
      simp [Category.id_comp, (e Y).hom_inv_id]
    have map_comp_G : ∀ {Y Z W : D} (g : Y ⟶ Z) (h : Z ⟶ W),
        Gmap (g ≫ h) = Gmap g ≫ Gmap h := by
      intro Y Z W g h
      apply hFaith
      rw [F.map_comp, Gmap_spec (g ≫ h), Gmap_spec g, Gmap_spec h]
      simp only [Category.assoc]
      rw [← Category.assoc ((e Z).inv) ((e Z).hom) (h ≫ (e W).inv)]
      rw [(e Z).inv_hom_id]
      simp only [Category.id_comp]
    let G : D ⥤ C :=
      { obj := Gobj
        map := Gmap
        map_id := map_id_G
        map_comp := map_comp_G }
    have e_nat : ∀ {Y Z : D} (g : Y ⟶ Z),
        F.map (G.map g) ≫ (e Z).hom = (e Y).hom ≫ g := by
      intro Y Z g
      change F.map (Gmap g) ≫ (e Z).hom = (e Y).hom ≫ g
      rw [Gmap_spec]
      simp [Category.assoc, (e Z).inv_hom_id]
    have counit_nat_inv : ∀ {Y Z : D} (g : Y ⟶ Z),
        g ≫ (e Z).inv = (e Y).inv ≫ F.map (G.map g) := by
      intro Y Z g
      have key : (e Y).inv ≫ F.map (G.map g) = g ≫ (e Z).inv := by
        calc (e Y).inv ≫ F.map (G.map g)
            = (e Y).inv ≫ F.map (G.map g) ≫ ((e Z).hom ≫ (e Z).inv) := by
                rw [(e Z).hom_inv_id, Category.comp_id]
          _ = (e Y).inv ≫ (F.map (G.map g) ≫ (e Z).hom) ≫ (e Z).inv := by
                simp [Category.assoc]
          _ = (e Y).inv ≫ ((e Y).hom ≫ g) ≫ (e Z).inv := by
                rw [e_nat g]
          _ = ((e Y).inv ≫ (e Y).hom) ≫ g ≫ (e Z).inv := by
                simp [Category.assoc]
          _ = g ≫ (e Z).inv := by
                rw [(e Y).inv_hom_id, Category.id_comp]
      exact key.symm
    let counitHom : NatTrans (G ⋙ F) (Functor.id D) :=
      { app := fun Y => (e Y).hom
        naturality := fun {Y Z} g => e_nat g }
    let counitInv : NatTrans (Functor.id D) (G ⋙ F) :=
      { app := fun Y => (e Y).inv
        naturality := fun {Y Z} g => counit_nat_inv g }
    have counitIso : NatIso (G ⋙ F) (Functor.id D) :=
      { hom := counitHom
        inv := counitInv
        hom_inv_id := by
          apply NatTrans.ext
          intro Y
          change (e Y).hom ≫ (e Y).inv = 𝟙 (F.obj (Gobj Y))
          exact (e Y).hom_inv_id
        inv_hom_id := by
          apply NatTrans.ext
          intro Y
          change (e Y).inv ≫ (e Y).hom = 𝟙 Y
          exact (e Y).inv_hom_id }
    let u : (X : C) → (X ⟶ G.obj (F.obj X)) :=
      fun X => (hFull (X := X) (Y := G.obj (F.obj X))
        ((e (F.obj X)).inv)).choose
    have u_spec : ∀ X, F.map (u X) = (e (F.obj X)).inv :=
      fun X => (hFull (X := X) (Y := G.obj (F.obj X))
        ((e (F.obj X)).inv)).choose_spec
    let v : (X : C) → (G.obj (F.obj X) ⟶ X) :=
      fun X => (hFull (X := G.obj (F.obj X)) (Y := X)
        ((e (F.obj X)).hom)).choose
    have v_spec : ∀ X, F.map (v X) = (e (F.obj X)).hom :=
      fun X => (hFull (X := G.obj (F.obj X)) (Y := X)
        ((e (F.obj X)).hom)).choose_spec
    have unit_law : ∀ X, u X ≫ v X = 𝟙 X ∧ v X ≫ u X = 𝟙 (G.obj (F.obj X)) := by
      intro X
      constructor
      · apply hFaith
        rw [F.map_comp, u_spec, v_spec, F.map_id]
        exact (e (F.obj X)).inv_hom_id
      · apply hFaith
        rw [F.map_comp, v_spec, u_spec, F.map_id]
        exact (e (F.obj X)).hom_inv_id
    have unit_nat : ∀ {X Y : C} (f : X ⟶ Y),
        f ≫ u Y = u X ≫ G.map (F.map f) := by
      intro X Y f
      apply hFaith
      rw [F.map_comp, F.map_comp]
      change F.map f ≫ F.map (u Y) = F.map (u X) ≫ F.map (G.map (F.map f))
      rw [u_spec, u_spec]
      change F.map f ≫ (e (F.obj Y)).inv =
        (e (F.obj X)).inv ≫ F.map (Gmap (F.map f))
      rw [Gmap_spec]
      rw [← Category.assoc ((e (F.obj X)).inv) ((e (F.obj X)).hom)
        (F.map f ≫ (e (F.obj Y)).inv)]
      rw [(e (F.obj X)).inv_hom_id]
      simp only [Category.id_comp]
    have unit_nat_inv : ∀ {X Y : C} (f : X ⟶ Y),
        G.map (F.map f) ≫ v Y = v X ≫ f := by
      intro X Y f
      have key : v X ≫ f = G.map (F.map f) ≫ v Y := by
        calc v X ≫ f
            = v X ≫ f ≫ (u Y ≫ v Y) := by
                rw [(unit_law Y).1, Category.comp_id]
          _ = v X ≫ (f ≫ u Y) ≫ v Y := by
                simp [Category.assoc]
          _ = v X ≫ (u X ≫ G.map (F.map f)) ≫ v Y := by
                rw [unit_nat f]
          _ = (v X ≫ u X) ≫ G.map (F.map f) ≫ v Y := by
                simp [Category.assoc]
          _ = G.map (F.map f) ≫ v Y := by
                rw [(unit_law X).2, Category.id_comp]
      exact key.symm
    let unitHom : NatTrans (Functor.id C) (F ⋙ G) :=
      { app := fun X => u X
        naturality := fun {X Y} f => unit_nat f }
    let unitInv : NatTrans (F ⋙ G) (Functor.id C) :=
      { app := fun X => v X
        naturality := fun {X Y} f => unit_nat_inv f }
    have unitIso : NatIso (Functor.id C) (F ⋙ G) :=
      { hom := unitHom
        inv := unitInv
        hom_inv_id := by
          apply NatTrans.ext
          intro X
          simpa [NatTrans.vcomp_app, unitHom, unitInv] using (unit_law X).1
        inv_hom_id := by
          apply NatTrans.ext
          intro X
          simpa [NatTrans.vcomp_app, unitHom, unitInv] using (unit_law X).2 }
    exact ⟨{ functor := F
             inverse := G
             unitIso := unitIso
             counitIso := counitIso }, rfl⟩

theorem Yoneda.equivalence_ff_essSurj {C : Type u} {D : Type v}
    [Category C] [Category D]
    (F : C ⥤ D) :
    (∃ E : Equivalence C D, E.functor = F) ↔
    Functor.Full F ∧ Functor.Faithful F ∧ Functor.EssSurj F := by
  constructor
  · rintro ⟨E, rfl⟩
    let F := E.functor
    let G := E.inverse
    let η := E.unitIso
    let ε := E.counitIso
    have unit_nat : ∀ {X Y : C} (f : X ⟶ Y),
        G.map (F.map f) = η.inv.app X ≫ f ≫ η.hom.app Y := by
      intro X Y f
      have h : η.hom.app X ≫ G.map (F.map f) = f ≫ η.hom.app Y := by
        have hh := (η.hom).naturality f
        change f ≫ η.hom.app Y = η.hom.app X ≫ G.map (F.map f) at hh
        exact hh.symm
      have hX : η.inv.app X ≫ η.hom.app X = 𝟙 (G.obj (F.obj X)) :=
        (Iso.componentIso η X).inv_hom_id
      calc G.map (F.map f)
          = (η.inv.app X ≫ η.hom.app X) ≫ G.map (F.map f) := by
              rw [hX, Category.id_comp]
        _ = η.inv.app X ≫ (η.hom.app X ≫ G.map (F.map f)) := by
              rw [Category.assoc]
        _ = η.inv.app X ≫ (f ≫ η.hom.app Y) := by rw [h]
        _ = η.inv.app X ≫ f ≫ η.hom.app Y := rfl
    refine ⟨?_, ?_, ?_⟩
    · intro X Y g
      let f₀ : X ⟶ Y := η.hom.app X ≫ G.map g ≫ η.inv.app Y
      refine ⟨f₀, ?_⟩
      have hG : G.map (F.map f₀) = G.map g := by
        rw [unit_nat f₀]
        dsimp only [f₀]
        have hX : η.inv.app X ≫ η.hom.app X = 𝟙 (G.obj (F.obj X)) :=
          (Iso.componentIso η X).inv_hom_id
        have hY : η.inv.app Y ≫ η.hom.app Y = 𝟙 (G.obj (F.obj Y)) :=
          (Iso.componentIso η Y).inv_hom_id
        simp only [Category.assoc]
        rw [← Category.assoc (η.inv.app X) (η.hom.app X), hX, Category.id_comp]
        rw [hY, Category.comp_id]
      have hG' : F.map (G.map (F.map f₀)) = F.map (G.map g) := by rw [hG]
      have hεf : F.map (G.map (F.map f₀)) ≫ ε.hom.app (F.obj Y)
          = ε.hom.app (F.obj X) ≫ F.map f₀ := by
        have hh := (ε.hom).naturality (F.map f₀)
        change F.map (G.map (F.map f₀)) ≫ ε.hom.app (F.obj Y)
          = ε.hom.app (F.obj X) ≫ F.map f₀ at hh
        exact hh
      have hεg : F.map (G.map g) ≫ ε.hom.app (F.obj Y)
          = ε.hom.app (F.obj X) ≫ g := by
        have hh := (ε.hom).naturality g
        change F.map (G.map g) ≫ ε.hom.app (F.obj Y)
          = ε.hom.app (F.obj X) ≫ g at hh
        exact hh
      have heq : ε.hom.app (F.obj X) ≫ F.map f₀ = ε.hom.app (F.obj X) ≫ g := by
        rw [← hεf, hG', hεg]
      exact Iso.cancel_left (Iso.componentIso ε (F.obj X)) heq
    · intro X Y f g hf
      have h1 : G.map (F.map f) = η.inv.app X ≫ f ≫ η.hom.app Y := unit_nat f
      have h2 : G.map (F.map g) = η.inv.app X ≫ g ≫ η.hom.app Y := unit_nat g
      have h3 : η.inv.app X ≫ (f ≫ η.hom.app Y) = η.inv.app X ≫ (g ≫ η.hom.app Y) := by
        rw [← h1, hf, h2]
      have h4 : f ≫ η.hom.app Y = g ≫ η.hom.app Y :=
        Iso.cancel_left (Iso.componentIso η X).symm h3
      exact Iso.cancel_right (Iso.componentIso η Y) h4
    · intro Y
      exact ⟨G.obj Y, ⟨Iso.componentIso ε Y⟩⟩
  · rintro ⟨hFull, hFaith, hEss⟩
    let Gobj : D → C := fun Y => (hEss Y).choose
    let e : (Y : D) → F.obj (Gobj Y) ≅ Y :=
      fun Y => Iso.ofNonempty (hEss Y).choose_spec
    let Gmap : {Y Z : D} → (Y ⟶ Z) → (Gobj Y ⟶ Gobj Z) :=
      fun {Y Z} g => (hFull (X := Gobj Y) (Y := Gobj Z)
        ((e Y).hom ≫ g ≫ (e Z).inv)).choose
    have Gmap_spec : ∀ {Y Z : D} (g : Y ⟶ Z),
        F.map (Gmap g) = (e Y).hom ≫ g ≫ (e Z).inv :=
      fun {Y Z} g => (hFull (X := Gobj Y) (Y := Gobj Z)
        ((e Y).hom ≫ g ≫ (e Z).inv)).choose_spec
    have map_id_G : ∀ Y, Gmap (𝟙 Y) = 𝟙 (Gobj Y) := by
      intro Y
      apply hFaith
      rw [F.map_id, Gmap_spec]
      simp [Category.id_comp, (e Y).hom_inv_id]
    have map_comp_G : ∀ {Y Z W : D} (g : Y ⟶ Z) (h : Z ⟶ W),
        Gmap (g ≫ h) = Gmap g ≫ Gmap h := by
      intro Y Z W g h
      apply hFaith
      rw [F.map_comp, Gmap_spec (g ≫ h), Gmap_spec g, Gmap_spec h]
      simp only [Category.assoc]
      rw [← Category.assoc ((e Z).inv) ((e Z).hom) (h ≫ (e W).inv)]
      rw [(e Z).inv_hom_id]
      simp only [Category.id_comp]
    let G : D ⥤ C :=
      { obj := Gobj
        map := Gmap
        map_id := map_id_G
        map_comp := map_comp_G }
    have e_nat : ∀ {Y Z : D} (g : Y ⟶ Z),
        F.map (G.map g) ≫ (e Z).hom = (e Y).hom ≫ g := by
      intro Y Z g
      change F.map (Gmap g) ≫ (e Z).hom = (e Y).hom ≫ g
      rw [Gmap_spec]
      simp [Category.assoc, (e Z).inv_hom_id]
    have counit_nat_inv : ∀ {Y Z : D} (g : Y ⟶ Z),
        g ≫ (e Z).inv = (e Y).inv ≫ F.map (G.map g) := by
      intro Y Z g
      have key : (e Y).inv ≫ F.map (G.map g) = g ≫ (e Z).inv := by
        calc (e Y).inv ≫ F.map (G.map g)
            = (e Y).inv ≫ F.map (G.map g) ≫ ((e Z).hom ≫ (e Z).inv) := by
                rw [(e Z).hom_inv_id, Category.comp_id]
          _ = (e Y).inv ≫ (F.map (G.map g) ≫ (e Z).hom) ≫ (e Z).inv := by
                simp [Category.assoc]
          _ = (e Y).inv ≫ ((e Y).hom ≫ g) ≫ (e Z).inv := by
                rw [e_nat g]
          _ = ((e Y).inv ≫ (e Y).hom) ≫ g ≫ (e Z).inv := by
                simp [Category.assoc]
          _ = g ≫ (e Z).inv := by
                rw [(e Y).inv_hom_id, Category.id_comp]
      exact key.symm
    let counitHom : NatTrans (G ⋙ F) (Functor.id D) :=
      { app := fun Y => (e Y).hom
        naturality := fun {Y Z} g => e_nat g }
    let counitInv : NatTrans (Functor.id D) (G ⋙ F) :=
      { app := fun Y => (e Y).inv
        naturality := fun {Y Z} g => counit_nat_inv g }
    have counitIso : NatIso (G ⋙ F) (Functor.id D) :=
      { hom := counitHom
        inv := counitInv
        hom_inv_id := by
          apply NatTrans.ext
          intro Y
          change (e Y).hom ≫ (e Y).inv = 𝟙 (F.obj (Gobj Y))
          exact (e Y).hom_inv_id
        inv_hom_id := by
          apply NatTrans.ext
          intro Y
          change (e Y).inv ≫ (e Y).hom = 𝟙 Y
          exact (e Y).inv_hom_id }
    let u : (X : C) → (X ⟶ G.obj (F.obj X)) :=
      fun X => (hFull (X := X) (Y := G.obj (F.obj X))
        ((e (F.obj X)).inv)).choose
    have u_spec : ∀ X, F.map (u X) = (e (F.obj X)).inv :=
      fun X => (hFull (X := X) (Y := G.obj (F.obj X))
        ((e (F.obj X)).inv)).choose_spec
    let v : (X : C) → (G.obj (F.obj X) ⟶ X) :=
      fun X => (hFull (X := G.obj (F.obj X)) (Y := X)
        ((e (F.obj X)).hom)).choose
    have v_spec : ∀ X, F.map (v X) = (e (F.obj X)).hom :=
      fun X => (hFull (X := G.obj (F.obj X)) (Y := X)
        ((e (F.obj X)).hom)).choose_spec
    have unit_law : ∀ X, u X ≫ v X = 𝟙 X ∧ v X ≫ u X = 𝟙 (G.obj (F.obj X)) := by
      intro X
      constructor
      · apply hFaith
        rw [F.map_comp, u_spec, v_spec, F.map_id]
        exact (e (F.obj X)).inv_hom_id
      · apply hFaith
        rw [F.map_comp, v_spec, u_spec, F.map_id]
        exact (e (F.obj X)).hom_inv_id
    have unit_nat : ∀ {X Y : C} (f : X ⟶ Y),
        f ≫ u Y = u X ≫ G.map (F.map f) := by
      intro X Y f
      apply hFaith
      rw [F.map_comp, F.map_comp]
      change F.map f ≫ F.map (u Y) = F.map (u X) ≫ F.map (G.map (F.map f))
      rw [u_spec, u_spec]
      change F.map f ≫ (e (F.obj Y)).inv =
        (e (F.obj X)).inv ≫ F.map (Gmap (F.map f))
      rw [Gmap_spec]
      rw [← Category.assoc ((e (F.obj X)).inv) ((e (F.obj X)).hom)
        (F.map f ≫ (e (F.obj Y)).inv)]
      rw [(e (F.obj X)).inv_hom_id]
      simp only [Category.id_comp]
    have unit_nat_inv : ∀ {X Y : C} (f : X ⟶ Y),
        G.map (F.map f) ≫ v Y = v X ≫ f := by
      intro X Y f
      have key : v X ≫ f = G.map (F.map f) ≫ v Y := by
        calc v X ≫ f
            = v X ≫ f ≫ (u Y ≫ v Y) := by
                rw [(unit_law Y).1, Category.comp_id]
          _ = v X ≫ (f ≫ u Y) ≫ v Y := by
                simp [Category.assoc]
          _ = v X ≫ (u X ≫ G.map (F.map f)) ≫ v Y := by
                rw [unit_nat f]
          _ = (v X ≫ u X) ≫ G.map (F.map f) ≫ v Y := by
                simp [Category.assoc]
          _ = G.map (F.map f) ≫ v Y := by
                rw [(unit_law X).2, Category.id_comp]
      exact key.symm
    let unitHom : NatTrans (Functor.id C) (F ⋙ G) :=
      { app := fun X => u X
        naturality := fun {X Y} f => unit_nat f }
    let unitInv : NatTrans (F ⋙ G) (Functor.id C) :=
      { app := fun X => v X
        naturality := fun {X Y} f => unit_nat_inv f }
    have unitIso : NatIso (Functor.id C) (F ⋙ G) :=
      { hom := unitHom
        inv := unitInv
        hom_inv_id := by
          apply NatTrans.ext
          intro X
          simpa [NatTrans.vcomp_app, unitHom, unitInv] using (unit_law X).1
        inv_hom_id := by
          apply NatTrans.ext
          intro X
          simpa [NatTrans.vcomp_app, unitHom, unitInv] using (unit_law X).2 }
    exact ⟨{ functor := F
             inverse := G
             unitIso := unitIso
             counitIso := counitIso }, rfl⟩

NewTheorem Yoneda.equivalence_ff_essSurj
DisabledTheorem Yoneda.equivalence_ff_essSurj
