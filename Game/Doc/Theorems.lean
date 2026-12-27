import GameApi

/-- Left identity law: `𝟙 X ≫ f = f`. -/
TheoremDoc Yoneda.Category.id_comp as "Category.id_comp" in "Categories" insert "Category.id_comp"
/-- Right identity law: `f ≫ 𝟙 Y = f`. -/
TheoremDoc Yoneda.Category.comp_id as "Category.comp_id" in "Categories" insert "Category.comp_id"
/-- Associativity of composition: `(f ≫ g) ≫ h = f ≫ (g ≫ h)`. -/
TheoremDoc Yoneda.Category.assoc as "Category.assoc" in "Categories" insert "Category.assoc"

/-- Two pairs are equal if their first and second components are equal. -/
TheoremDoc Prod.ext as "Prod.ext" in "Core" insert "Prod.ext"
/-- Two subtype elements are equal if their underlying values are equal. -/
TheoremDoc Subtype.ext as "Subtype.ext" in "Core" insert "Subtype.ext"
/-- Equality of two constructed isomorphisms reduces to equality of their forward and inverse arrows; the proposition proof fields are ignored. -/
TheoremDoc Yoneda.Iso.mk.injEq as "Iso.mk.injEq" in "Isomorphisms" insert "Iso.mk.injEq"

/-- Reflexivity of equality. -/
TheoremDoc Eq.refl as "Eq.refl" in "Equalities" insert "Eq.refl"
/-- Symmetry of equality. -/
TheoremDoc Eq.symm as "Eq.symm" in "Equalities" insert "Eq.symm"
/-- Transitivity of equality. -/
TheoremDoc Eq.trans as "Eq.trans" in "Equalities" insert "Eq.trans"
/-- Apply a function to both sides of an equality. -/
TheoremDoc congrArg as "congrArg" in "Equalities" insert "congrArg ($) $"
/-- Function extensionality: pointwise equal functions are equal. -/
TheoremDoc funext as "funext" in "Equalities" insert "funext"
/-- Prove a conjunction by proving both components. -/
TheoremDoc And.intro as "And.intro" in "Logic" insert "And.intro"
/-- Extract the left component of a conjunction. -/
TheoremDoc And.left as "And.left" in "Logic" insert "And.left"
/-- Extract the right component of a conjunction. -/
TheoremDoc And.right as "And.right" in "Logic" insert "And.right"
/-- Prove an iff by proving both implications. -/
TheoremDoc Iff.intro as "Iff.intro" in "Logic" insert "Iff.intro"
/-- Prove an existential by supplying a witness and its property. -/
TheoremDoc Exists.intro as "Exists.intro" in "Logic" insert "Exists.intro"

/-- Identity law for functions viewed as morphisms in `Set`. -/
TheoremDoc Yoneda.type_id as "type_id" in "Functors" insert "type_id"
/-- Composition law for functions viewed as morphisms in `Set`. -/
TheoremDoc Yoneda.type_comp as "type_comp" in "Functors" insert "type_comp"
/-- Identity in an opposite category is the underlying identity. -/
TheoremDoc Yoneda.op_id_eq as "op_id_eq" in "Functors" insert "op_id_eq"
/-- Composition in an opposite category reverses the underlying composition. -/
TheoremDoc Yoneda.op_comp_eq as "op_comp_eq" in "Functors" insert "op_comp_eq"
/-- Identity in a product category is componentwise. -/
TheoremDoc Yoneda.prod_id_eq as "prod_id_eq" in "Functors" insert "prod_id_eq"
/-- Composition in a product category is componentwise. -/
TheoremDoc Yoneda.prod_comp_eq as "prod_comp_eq" in "Functors" insert "prod_comp_eq"
/-- A functor preserves identity arrows. -/
TheoremDoc Yoneda.Functor.map_id as "Functor.map_id" in "Functors" insert "Functor.map_id"
/-- A functor preserves composition. -/
TheoremDoc Yoneda.Functor.map_comp as "Functor.map_comp" in "Functors" insert "Functor.map_comp"

/-- Bundled isomorphisms are determined by their forward arrow, and so are their inverses. -/
TheoremDoc Yoneda.Iso.ext_inv as "Iso.ext_inv" in "World 1" insert "Iso.ext_inv"
/-- Bundled isomorphisms are determined by their forward arrow. -/
TheoremDoc Yoneda.Iso.ext as "Iso.ext" in "World 1" insert "Iso.ext"
/-- Every identity arrow is an isomorphism. -/
TheoremDoc Yoneda.IsIso.id as "IsIso.id" in "World 1" insert "IsIso.id"
/-- Composites of isomorphisms are isomorphisms. -/
TheoremDoc Yoneda.IsIso.comp as "IsIso.comp" in "World 1" insert "IsIso.comp"
/-- A left inverse and a right inverse of the same map coincide, and give an isomorphism. -/
TheoremDoc Yoneda.IsIso.of_left_inv_of_right_inv as "IsIso.of_left_inv_of_right_inv" in "World 1" insert "IsIso.of_left_inv_of_right_inv"
/-- Cancellation on the left of an isomorphism. -/
TheoremDoc Yoneda.Iso.cancel_left as "Iso.cancel_left" in "World 1" insert "Iso.cancel_left"
/-- Cancellation on the right of an isomorphism. -/
TheoremDoc Yoneda.Iso.cancel_right as "Iso.cancel_right" in "World 1" insert "Iso.cancel_right"

/-- Composition of morphisms in the comma category is compatible with the defining square. -/
TheoremDoc Yoneda.comma_comp_compat as "comma_comp_compat" in "World 2" insert "comma_comp_compat"
/-- Fully faithful functors reflect isomorphisms. -/
TheoremDoc Yoneda.reflects_iso as "reflects_iso" in "World 2" insert "reflects_iso"
/-- The identity functor is full and faithful. -/
TheoremDoc Yoneda.Functor.id_full_and_faithful as "Functor.id_full_and_faithful" in "World 2" insert "Functor.id_full_and_faithful"
/-- A composite of full functors is full. -/
TheoremDoc Yoneda.Functor.full_comp as "Functor.full_comp" in "World 2" insert "Functor.full_comp"
/-- A composite of faithful functors is faithful. -/
TheoremDoc Yoneda.Functor.faithful_comp as "Functor.faithful_comp" in "World 2" insert "Functor.faithful_comp"
/-- The first factor of a faithful composite is faithful. -/
TheoremDoc Yoneda.Functor.faithful_of_comp as "Functor.faithful_of_comp" in "World 2" insert "Functor.faithful_of_comp"

/-- Extensionality for natural transformations. -/
TheoremDoc Yoneda.NatTrans.ext as "NatTrans.ext" in "World 3" insert "NatTrans.ext"
/-- The component formula for the identity natural transformation. -/
TheoremDoc Yoneda.NatTrans.id_app as "NatTrans.id_app" in "World 3" insert "NatTrans.id_app"
/-- The component formula for vertical composition. -/
TheoremDoc Yoneda.NatTrans.vcomp_app as "NatTrans.vcomp_app" in "World 3" insert "NatTrans.vcomp_app"
/-- Associativity of vertical composition. -/
TheoremDoc Yoneda.NatTrans.vcomp_assoc as "NatTrans.vcomp_assoc" in "World 3" insert "NatTrans.vcomp_assoc"
/-- Left identity law for vertical composition. -/
TheoremDoc Yoneda.NatTrans.id_vcomp as "NatTrans.id_vcomp" in "World 3" insert "NatTrans.id_vcomp"
/-- Right identity law for vertical composition. -/
TheoremDoc Yoneda.NatTrans.vcomp_id as "NatTrans.vcomp_id" in "World 3" insert "NatTrans.vcomp_id"
/-- The component formula for horizontal composition. -/
TheoremDoc Yoneda.NatTrans.hcomp_app as "NatTrans.hcomp_app" in "World 3" insert "NatTrans.hcomp_app"
/-- Associativity of horizontal composition. -/
TheoremDoc Yoneda.NatTrans.hcomp_assoc as "NatTrans.hcomp_assoc" in "World 3" insert "NatTrans.hcomp_assoc"
/-- Left identity law for horizontal composition. -/
TheoremDoc Yoneda.NatTrans.id_hcomp as "NatTrans.id_hcomp" in "World 3" insert "NatTrans.id_hcomp"
/-- Right identity law for horizontal composition. -/
TheoremDoc Yoneda.NatTrans.hcomp_id as "NatTrans.hcomp_id" in "World 3" insert "NatTrans.hcomp_id"
/-- The interchange law for vertical and horizontal composition. -/
TheoremDoc Yoneda.NatTrans.interchange as "NatTrans.interchange" in "World 3" insert "NatTrans.interchange"
/-- Naturality on a product category is equivalent to naturality in each variable. -/
TheoremDoc Yoneda.NatTrans.naturality_prod_iff as "NatTrans.naturality_prod_iff" in "World 3" insert "NatTrans.naturality_prod_iff"
/-- The pointwise inverse of a natural transformation is natural. -/
TheoremDoc Yoneda.NatTrans.naturality_of_pointwise_inverse as "NatTrans.naturality_of_pointwise_inverse" in "World 3" insert "NatTrans.naturality_of_pointwise_inverse"
/-- The identity arrow in the functor category is the identity natural transformation. -/
TheoremDoc Yoneda.natTrans_id_eq as "natTrans_id_eq" in "World 3" insert "natTrans_id_eq"
/-- Composition in the functor category is vertical composition. -/
TheoremDoc Yoneda.natTrans_vcomp_eq as "natTrans_vcomp_eq" in "World 3" insert "natTrans_vcomp_eq"
/-- A natural transformation is an isomorphism iff all its components are isomorphisms. -/
TheoremDoc Yoneda.isIso_natTrans_iff_components as "isIso_natTrans_iff_components" in "World 3" insert "isIso_natTrans_iff_components"
/-- Equivalences reflect isomorphisms. -/
TheoremDoc Yoneda.Equivalence.reflects_iso as "Equivalence.reflects_iso" in "World 3" insert "Equivalence.reflects_iso"
/-- An equivalence is precisely a full, faithful and essentially surjective functor. -/
TheoremDoc Yoneda.equivalence_ff_essSurj as "equivalence_ff_essSurj" in "World 3" insert "equivalence_ff_essSurj"
