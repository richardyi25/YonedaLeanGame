import Game.Levels.World2.L04_CommaCompCompat

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World2"
Level 5

Title "The comma category `F ↓ G` is a category"

Introduction "
Now prove that the comma category category satisfies the category axioms
"

/-- Now may be a good time to talk about `<;>`. If you have a tactic that splits the goal into two, e.g. certain cases of `constructor` or `ext`, and both goals that come out proceed very similarly, you can use `split_tactic <;> tactic1 <;> tactic2 <;> ... <;> tactic_n` where `split_tactic` is the goal-splitting tactic, and `tactic1`, `tactic2`, ... `tactic_n` are the tactics you want to apply to both goals.
-/
@[instance_reducible, instance]
Statement
    (preamble :=
      refine { Hom := fun X Y =>
                 { h : (X.left ⟶ Y.left) × (X.right ⟶ Y.right) //
                   F.map h.1 ≫ Y.hom = X.hom ≫ G.map h.2 },
               id := fun X => ⟨(𝟙 X.left, 𝟙 X.right), by
                 rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]⟩,
               comp := fun {X Y Z} f g =>
                 ⟨(f.1.1 ≫ g.1.1, f.1.2 ≫ g.1.2), comma_comp_compat F G f g⟩,
               id_comp := ?_, comp_id := ?_, assoc := ?_ })
    {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E]
    (F : D ⥤ C) (G : E ⥤ C) : Category (Comma F G) := by
  · intro X Y f
    apply Subtype.ext
    ext <;> simp
  · intro X Y f
    apply Subtype.ext
    ext <;> simp
  · intro W X Y Z f g h
    apply Subtype.ext
    ext <;> simp [Category.assoc]

instance Yoneda.Comma.category {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E]
    (F : D ⥤ C) (G : E ⥤ C) : Category (Comma F G) where
  Hom X Y := { h : (X.left ⟶ Y.left) × (X.right ⟶ Y.right) //
    F.map h.1 ≫ Y.hom = X.hom ≫ G.map h.2 }
  id X := ⟨(𝟙 X.left, 𝟙 X.right), by
    rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]⟩
  comp {X Y Z} f g := ⟨(f.1.1 ≫ g.1.1, f.1.2 ≫ g.1.2), comma_comp_compat F G f g⟩
  id_comp {X Y} f := by
    apply Subtype.ext
    ext <;> simp
  comp_id {X Y} f := by
    apply Subtype.ext
    ext <;> simp
  assoc {W X Y Z} f g h := by
    apply Subtype.ext
    ext <;> simp [Category.assoc]

NewDefinition Yoneda.Comma.category
DisabledDefinition Yoneda.Comma.category
