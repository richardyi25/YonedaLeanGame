import GameApi

/-- The data of a category: for every pair of objects a type of morphisms, an identity morphism, and a composition operation. -/
DefinitionDoc Yoneda.CategoryStruct as "CategoryStruct" in "Categories" insert "CategoryStruct"

/-- A category is a `CategoryStruct` whose composition is associative and has identities on both sides. -/
DefinitionDoc Yoneda.Category as "Category" in "Categories" insert "Category"

/-- `IsIso f` means that there exists an inverse `g` with `f ≫ g = 𝟙 X` and `g ≫ f = 𝟙 Y`. -/
DefinitionDoc Yoneda.IsIso as "IsIso" in "Isomorphisms" insert "IsIso"

/-- A bundled isomorphism, consisting of a forward arrow, an inverse, and the two inverse laws. -/
DefinitionDoc Yoneda.Iso as "Iso" in "Isomorphisms" insert "Iso"

/-- The inverse arrow of a bundled isomorphism. -/
DefinitionDoc Yoneda.Iso.inv as "Iso.inv" in "Isomorphisms" insert "Iso.inv"

/-- The one-object type associated to a monoid `M`. -/
DefinitionDoc Yoneda.SingleObj as "SingleObj" in "Categories" insert "SingleObj"

/-- The object type of the opposite category `Cᵒᵖ`: the same objects as `C`, with all arrows reversed. -/
DefinitionDoc Yoneda.Op as "Op" in "Categories" insert "Op"

/-- An object of the slice category `C/c` is an object `X : C` together with an arrow `X ⟶ c`. -/
DefinitionDoc Yoneda.Over as "Over" in "Slice categories" insert "Over"

/-- An object of the coslice category `c/C` is an object `X : C` together with an arrow `c ⟶ X`. -/
DefinitionDoc Yoneda.Under as "Under" in "Slice categories" insert "Under"

/-- Postcomposition with `f : X ⟶ Y` sends `g : Z ⟶ X` to `g ≫ f : Z ⟶ Y`. -/
DefinitionDoc Yoneda.postcomp as "postcomp" in "Hom-maps" insert "postcomp"

/-- Precomposition with `f : X ⟶ Y` sends `h : Y ⟶ Z` to `f ≫ h : X ⟶ Z`. -/
DefinitionDoc Yoneda.precomp as "precomp" in "Hom-maps" insert "precomp"

/-- `Function.Bijective f` is defined as `Function.Injective f ∧ Function.Surjective f`. -/
DefinitionDoc Function.Bijective as "Bijective" in "Functions" insert "Function.Bijective"

/-- A function is injective when equal outputs have equal inputs. -/
DefinitionDoc Function.Injective as "Injective" in "Functions" insert "Function.Injective"

/-- A function is surjective when every value in the codomain has a preimage. -/
DefinitionDoc Function.Surjective as "Surjective" in "Functions" insert "Function.Surjective"

/-- The category instance on `SingleObj M` coming from a monoid `M`. -/
DefinitionDoc Yoneda.SingleObj.category as "SingleObj.category" in "Categories" insert "SingleObj.category"

/-- A functor: an object map and a map on hom-types preserving identities and composition. -/
DefinitionDoc Yoneda.Functor as "Functor" in "Functors" insert "Functor"

/-- The identity functor on a category. -/
DefinitionDoc Yoneda.Functor.id as "Functor.id" in "Functors" insert "Functor.id"

/-- A functor is full when every arrow between images is in the image of its arrow map. -/
DefinitionDoc Yoneda.Functor.Full as "Functor.Full" in "Functors" insert "Functor.Full"

/-- A functor is faithful when its action on each hom-type is injective. -/
DefinitionDoc Yoneda.Functor.Faithful as "Functor.Faithful" in "Functors" insert "Functor.Faithful"

/-- The first projection functor from a product category. -/
DefinitionDoc Yoneda.Functor.fst as "Functor.fst" in "Functors" insert "Functor.fst"

/-- The second projection functor from a product category. -/
DefinitionDoc Yoneda.Functor.snd as "Functor.snd" in "Functors" insert "Functor.snd"

/-- An object of the comma category `F ↓ G`. -/
DefinitionDoc Yoneda.Comma as "Comma" in "Comma categories" insert "Comma"

/-- A contravariant functor is a functor on the opposite source category. -/
DefinitionDoc Yoneda.Contravariant as "Contravariant" in "Functors" insert "Contravariant"

/-- A presheaf is a contravariant functor into types. -/
DefinitionDoc Yoneda.Presheaf as "Presheaf" in "Functors" insert "Presheaf"

/-- Composition of functors. -/
DefinitionDoc Yoneda.Functor.comp as "Functor.comp" in "Functors" insert "Functor.comp"

/-- The opposite of a functor. -/
DefinitionDoc Yoneda.Functor.op as "Functor.op" in "Functors" insert "Functor.op"

/-- The category instance on a comma category. -/
DefinitionDoc Yoneda.Comma.category as "Comma.category" in "Comma categories" insert "Comma.category"

/-- A functor sends isomorphisms to isomorphisms. -/
DefinitionDoc Yoneda.Functor.mapIso as "Functor.mapIso" in "Functors" insert "Functor.mapIso"

/-- A natural transformation between two functors. -/
DefinitionDoc Yoneda.NatTrans as "NatTrans" in "Natural transformations" insert "NatTrans"

/-- The inverse of a bundled isomorphism. -/
DefinitionDoc Yoneda.Iso.symm as "Iso.symm" in "Isomorphisms" insert "Iso.symm"

/-- Choose an isomorphism from a `Nonempty` proof. -/
DefinitionDoc Yoneda.Iso.ofNonempty as "Iso.ofNonempty" in "Isomorphisms" insert "Iso.ofNonempty"

/-- A functor is essentially surjective when every object is isomorphic to an object in its image. -/
DefinitionDoc Yoneda.Functor.EssSurj as "Functor.EssSurj" in "Functors" insert "Functor.EssSurj"

/-- The identity natural transformation on a functor. -/
DefinitionDoc Yoneda.NatTrans.id as "NatTrans.id" in "Natural transformations" insert "NatTrans.id"

/-- Vertical composition of natural transformations. -/
DefinitionDoc Yoneda.NatTrans.vcomp as "NatTrans.vcomp" in "Natural transformations" insert "NatTrans.vcomp"

/-- Horizontal composition of natural transformations. -/
DefinitionDoc Yoneda.NatTrans.hcomp as "NatTrans.hcomp" in "Natural transformations" insert "NatTrans.hcomp"

/-- Whiskering a natural transformation on the left by a functor. -/
DefinitionDoc Yoneda.NatTrans.whiskerLeft as "NatTrans.whiskerLeft" in "Natural transformations" insert "NatTrans.whiskerLeft"

/-- Whiskering a natural transformation on the right by a functor. -/
DefinitionDoc Yoneda.NatTrans.whiskerRight as "NatTrans.whiskerRight" in "Natural transformations" insert "NatTrans.whiskerRight"

/-- The functor category with functors as objects and natural transformations as arrows. -/
DefinitionDoc Yoneda.functorCategory as "functorCategory" in "Functor categories" insert "Yoneda.functorCategory"

/-- A natural isomorphism, i.e. an isomorphism in the functor category. -/
DefinitionDoc Yoneda.NatIso as "NatIso" in "Natural transformations" insert "NatIso"

/-- The component of a natural isomorphism as an isomorphism in the target category. -/
DefinitionDoc Yoneda.Iso.componentIso as "Iso.componentIso" in "Natural transformations" insert "Iso.componentIso"

/-- An equivalence of categories: inverse functors with natural isomorphisms witnessing the round trips. -/
DefinitionDoc Yoneda.Equivalence as "Equivalence" in "Equivalences" insert "Equivalence"
