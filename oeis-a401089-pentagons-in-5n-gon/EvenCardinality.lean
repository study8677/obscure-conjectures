import ExceptionalKeyIndex
import GenericKeyIndex

namespace A401089.EvenCardinality
open Lean.Grind RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords VertexRelabelling
open EvenPartition GenericKeyIndex ExceptionalKeyIndex OddCount

def Counted {α : Type} (N : Nat) (p : α→Prop) : Prop :=
  ∃ F : Fin N→α, (∀ i j,F i=F j → i=j) ∧ ∀ x,p x ↔ ∃ i,F i=x

theorem Counted.union {α : Type} {m n : Nat} {p q : α→Prop} (h : Counted m p)
    (k : Counted n q) (hd : ∀ x,¬(p x ∧ q x)) : Counted (m+n) (fun x => p x ∨ q x) := by
  obtain ⟨F,FI,FE⟩ := h
  obtain ⟨G,GI,GE⟩ := k
  let H (i : Fin (m+n)) := if hi : i.val<m then F ⟨i.val,hi⟩ else G ⟨i.val-m,by have := i.isLt; omega⟩
  have left (i : Fin m) : H ⟨i.val,by have := i.isLt; omega⟩=F i := dite_eq_left i.isLt
  have right (j : Fin n) : H ⟨m+j.val,by have := j.isLt; omega⟩=G j := by
    unfold H
    have hNo : ¬ m+j.val<m := by omega
    rw [dite_eq_right hNo]
    congr 1
    apply Fin.ext
    simp
  refine ⟨H,?_,?_⟩
  · intro i j hEq
    unfold H at hEq
    split at hEq <;> split at hEq
    · exact Fin.ext (congrArg (fun i : Fin m => i.val) (FI _ _ hEq))
    · exact False.elim (hd _ ⟨(FE _).mpr ⟨_,rfl⟩,(GE _).mpr ⟨_,hEq.symm⟩⟩)
    · exact False.elim (hd _ ⟨(FE _).mpr ⟨_,hEq.symm⟩,(GE _).mpr ⟨_,rfl⟩⟩)
    · have E := congrArg Fin.val (GI _ _ hEq)
      change i.val-m=j.val-m at E
      exact Fin.ext (by omega)
  · intro x
    constructor
    · rintro (hp|hq)
      · obtain ⟨i,rfl⟩ := (FE x).mp hp
        exact ⟨_,left i⟩
      · obtain ⟨j,rfl⟩ := (GE x).mp hq
        exact ⟨_,right j⟩
    · rintro ⟨i,rfl⟩
      unfold H
      split
      · exact Or.inl ((FE _).mpr ⟨_,rfl⟩)
      · exact Or.inr ((GE _).mpr ⟨_,rfl⟩)

theorem const_index (a : Nat) (ha : 0<a) :
    Counted (number (2*a)) (fun x : Int×(Int→Int) => constKey a x.1 x.2) := by
  let n := 2*a
  have hn : 0<n := by omega
  let F (i : Fin (number n)) : Int×(Int→Int) := (anchorCode n i.val,fun _ => offsetCode n i.val)
  refine ⟨F,?_,?_⟩
  · intro i j E
    exact Fin.ext (codes_injective n i.val j.val
      (Int.ofNat.inj (congrArg Prod.fst E)) (Int.ofNat.inj (congrFun (congrArg Prod.snd E) 0)))
  · rintro ⟨s,e⟩
    constructor
    · rintro ⟨u,rfl,hs0,hsU,hP,hL,hU⟩
      obtain ⟨i,hi,hS,hO⟩ := code_exhaustive n hn s.toNat u.toNat
        (by omega) (by omega) (by omega) (by omega)
      refine ⟨⟨i,hi⟩,Prod.ext ?_ ?_⟩
      · change (anchorCode n i:Int)=s; rw [hS]; omega
      · funext j; change (offsetCode n i:Int)=u; rw [hO]; omega
    · rintro ⟨i,E⟩
      obtain ⟨hA,hP,hL,hU⟩ := code_valid n hn i.val i.isLt
      have E1 := congrArg Prod.fst E
      have E2 := congrArg Prod.snd E
      change (anchorCode n i.val:Int)=s at E1
      change (fun _ : Int => (offsetCode n i.val:Int))=e at E2
      refine ⟨(offsetCode n i.val:Int),E2.symm,by omega,by omega,by omega,by omega,by omega⟩

def evenNumber (n : Nat) : Nat :=
  if n%3≠0 then 4*n*n else if n%12=6 then 4*n*n+25*n else 4*n*n+45*n

theorem assembly (a : Nat) :
    number (2*a)+(2*a)*(5*a)+(2*a)*extra a=evenNumber (2*a) := by
  have hBase : number (2*a)+(2*a)*(5*a)=4*(2*a)*(2*a) := by
    unfold number
    rw [show (3*(2*a)+1)/2=3*a by omega]
    grind
  rw [hBase]
  unfold extra evenNumber
  by_cases h3 : a%3=0
  · have h6 : (2*a)%12=6 ↔ (a/3)%2=1 := by omega
    have h2 : (2*a)%3=0 := by omega
    have hh : ¬ ((2*a)%3≠0) := fun h => h h2
    rw [ite_eq_left h3,ite_eq_right hh]
    by_cases h : (a/3)%2=0
    · rw [ite_eq_left h,ite_eq_right (by intro p; have := h6.mp p; omega),Nat.mul_comm (2*a) 45]
    · rw [ite_eq_right h,ite_eq_left (h6.mpr (by omega)),Nat.mul_comm (2*a) 25]
  · have h2 : (2*a)%3≠0 := by omega
    simp [h3,h2]

theorem even_key_index {a : Nat} (S : Setup a) :
    Counted (evenNumber (2*a)) (fun x : Int×(Int→Int) => S.data x.1 x.2) := by
  obtain ⟨G,hG,hGe⟩ := generic_key_index a S.positive
  obtain ⟨E,hE,hEe⟩ := exception_index S
  have gh : Counted ((2*a)*(5*a)) (fun x : Int×(Int→Int) => genericKey a x.1 x.2) :=
    ⟨G,hG,fun x => hGe x.1 x.2⟩
  have eh : Counted ((2*a)*extra a) (fun x : Int×(Int→Int) => exceptionKey S x.1 x.2) :=
    ⟨E,hE,fun x => hEe x.1 x.2⟩
  have all := ((const_index a S.positive).union gh
    (fun x => (keyed_classes_disjoint S x.1 x.2).1)).union eh (by
      intro x h
      have d := keyed_classes_disjoint S x.1 x.2
      exact h.1.elim (fun c => d.2.1 ⟨c,h.2⟩) (fun g => d.2.2 ⟨g,h.2⟩))
  rw [assembly] at all
  obtain ⟨F,hF,hFe⟩ := all
  refine ⟨F,hF,fun x => (even_partition S x.1 x.2).trans ?_⟩
  rw [← hFe x]
  exact or_assoc.symm

theorem even_cardinality_at_phase {a : Nat} (S : Setup a) :
    Counted (evenNumber (2*a)) (vertexSets S.phase (2*(a:Int)) S.w) := by
  classical
  let n : Int := 2*(a:Int)
  have hn : 0<n := by have := S.positive; omega
  have hN : S.phase (10*n)=(-1,0) := by rw [show 10*n=20*(a:Int) by omega]; exact S.hN
  have hs : ∀ j, 0<j → j<10*n → 0<(S.phase j).2 := fun j h k => S.upper j h (by omega)
  obtain ⟨K,hI,hK⟩ := even_key_index S
  have build (i : Fin (evenNumber (2*a))) :
      ∃ c q : ComplexPair Completion, RawInscribed S.phase n S.w c q ∧ Anchored S.phase n S.w c q (K i).1 0 (K i).2 := by
    exact offsets_produce_raw S.phase n hn S.h0 hN S.add S.unit hs _ _ ((hK (K i)).mpr ⟨i,rfl⟩)
  let c := fun i => Classical.choose (build i)
  let q := fun i => Classical.choose (Classical.choose_spec (build i))
  have hB i := Classical.choose_spec (Classical.choose_spec (build i))
  let F := fun i (v : ComplexPair Completion) => v∈vertices S.w (c i) (q i)
  refine ⟨F,?_,?_⟩
  · intro i j h
    have vEq (v : ComplexPair Completion) : v∈vertices S.w (c i) (q i) ↔ v∈vertices S.w (c j) (q j) :=
      Iff.of_eq (congrFun h v)
    have he := (anchored_same_set_iff S.phase n hn S.h0 hN S.add S.unit hs (c i) (q i) (c j) (q j)
        (hB i).1.1 (hB j).1.1 (K i).1 0 (K j).1 0 (K i).2 (K j).2 (hB i).2 (hB j).2).mp vEq
    exact hI i j (Prod.ext he.1 he.2)
  · intro X
    constructor
    · rintro ⟨cx,qx,rX,vX⟩
      obtain ⟨s,k,e,hd,hA⟩ := raw_inscribed_offsets S.phase n hn S.h0 hN S.add S.unit hs cx qx rX
      obtain ⟨i,hi⟩ := (hK (s,e)).mp hd
      have vEq := (anchored_same_set_iff S.phase n hn S.h0 hN S.add S.unit hs (c i) (q i) cx qx
        (hB i).1.1 rX.1 (K i).1 0 s k (K i).2 e (hB i).2 hA).mpr
          ⟨congrArg Prod.fst hi,congrArg Prod.snd hi⟩
      exact ⟨i,funext (fun v => propext ((vEq v).trans (vX v).symm))⟩
    · rintro ⟨i,rfl⟩
      exact ⟨c i,q i,(hB i).1,fun _ => Iff.rfl⟩

theorem even_cardinality (a : Nat) (ha : 0<a) :
    ∃ S : Setup a, Counted (evenNumber (2*a)) (vertexSets S.phase (2*(a:Int)) S.w) := by
  obtain ⟨P,h0,hN,add,unit,upper,_,exactP⟩ := CirclePolynomials.exists_primitive_ordered_phase (20*a) (by omega)
  rw [show ((20*a:Nat):Int)=20*(a:Int) by omega] at hN upper exactP
  let S : Setup a := ⟨P,ha,h0,hN,add,unit,upper,fun j h h' => exactP j h (by omega)⟩
  exact ⟨S,even_cardinality_at_phase S⟩

end A401089.EvenCardinality
