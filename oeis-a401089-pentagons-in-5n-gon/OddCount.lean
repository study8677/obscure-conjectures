import OddClassification
import VertexRelabelling

namespace A401089.OddCount
open Lean.Grind Std OrderedRing RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords
open VertexRelabelling GeometryResidueBridge OddClassification
attribute [local instance] Ring.intCast Semiring.natCast

theorem circleZ_real_positive (P : Int→Completion×Completion) (n e : Int)
    (_h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hs : ∀ j, 0<j → j<10*n → 0<(P j).2)
    (he : 0<e ∧ e<5*n) :
    0<(circleZ P e).re ↔ 2*e<5*n := by
  have h : 0<(P (e+e)).2 := hs _ (by omega) (by omega)
  have h2 : (P (4*e)).2 = (P (e+e)).1*((P (e+e)).2+(P (e+e)).2) := by
    rw [show 4*e=(e+e)+(e+e) by omega,ha]
    simp [OrderedCircle.cmul]
    grind
  have hD : 0<(P (e+e)).2+(P (e+e)).2 := by grind
  have sign : 0<(P (4*e)).2 ↔ 4*e<10*n := by
    constructor
    · intro hp
      by_cases heq : 4*e=10*n
      · rw [heq,hN] at hp
        grind
      · apply Classical.byContradiction
        intro hNot
        let j := 4*e-10*n
        have hj : 0<j ∧ j<10*n := by dsimp [j]; omega
        have hP := hs j hj.1 hj.2
        have hNeg : (P (4*e)).2= -(P j).2 := by
          rw [show 4*e=10*n+j by dsimp [j]; omega,ha,hN]
          simp [OrderedCircle.cmul]
          grind
        rw [hNeg] at hp
        grind
    · intro hp
      exact hs _ (by omega) hp
  change 0<(P (e+e)).1 ↔ _
  constructor
  · intro H
    have R : 0<(P (4*e)).2 := h2.symm ▸ mul_pos H hD
    have hh := sign.mp R
    omega
  · intro H
    have R := sign.mpr (by omega : 4*e<10*n)
    rw [h2] at R
    rcases OrderedRing.mul_pos_iff.mp R with hP | hP
    · exact hP.1
    · grind

theorem constant_offset_exact (P : Int→Completion×Completion) (n : Int) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*n → 0<(P j).2) (s e : Int) :
    OffsetData P n (unitPhase5 P n hn h0 hN ha hu hs) s (fun _ => e) ↔
      (0≤s ∧ s<2*n ∧ e%2=s%2 ∧ n≤e ∧ 2*e<5*n) := by
  let w := unitPhase5 P n hn h0 hN ha hu hs
  let u : Completion := (circleZ P e).re
  constructor
  · intro h
    obtain ⟨hl,hh,he,hperiod,hMean,hMode,hFit⟩ := h
    have hA := he 0
    have hE : 0<e ∧ e<5*n := ⟨hA.1,hA.2.1⟩
    have hS := hFit 0
    change e-e≤2*n ∧ e-e≤2*n ∧ 2*n≤e+e ∧ e+e≤8*n at hS
    have hU : 0<u := by
      change 0<u+u+u+u+u at hMean
      grind
    exact ⟨hl,hh,hA.2.2,by omega,(circleZ_real_positive P n e h0 hN ha hs hE).mp hU⟩
  · rintro ⟨hl,hh,hp,hE,hUp⟩
    have H : 0<e ∧ e<5*n := by omega
    refine ⟨hl,hh,fun _ => ⟨H.1,H.2,hp⟩,fun _ => rfl,?_,?_,?_⟩
    · have hU := (circleZ_real_positive P n e h0 hN ha hs H).mpr hUp
      change 0<u+u+u+u+u
      grind
    · change sum5 (fun j => real u*w.atIndex (j*2))=0
      rw [← sum5_mul_left,phase5_kernel w 2,ite_eq_right (by decide),Semiring.mul_zero]
    · intro j
      change e-e≤2*n ∧ e-e≤2*n ∧ 2*n≤e+e ∧ e+e≤8*n
      omega


theorem periodic_five_const {B : Type} (e : Int→B)
    (hp : ∀ j,e (j+5)=e j) (h : ∀ k : Nat,k<5 → e k=e 0) :
    e=fun _ => e 0 := by
  have nn (j : Int) (k : Nat) : e (j+5*(k:Int))=e j := by
    induction k with
    | zero => rw [show j+5*(0:Nat)=j by omega]
    | succ k ih =>
      rw [show j+5*((k+1:Nat):Int)=j+5*(k:Int)+5 by omega,hp,ih]
  have zz (j k : Int) : e (j+5*k)=e j := by
    by_cases hk : 0≤k
    · have hh : (k.toNat:Int)=k := by omega
      simpa only [hh] using nn j k.toNat
    · have hh : ((-k).toNat:Int)= -k := by omega
      have H := nn (j+5*k) (-k).toNat
      rw [hh,show j+5*k+5*(-k)=j by omega] at H
      exact H.symm
  funext j
  have hN : 0≤j%5 := Int.emod_nonneg _ (by decide)
  have hT : j%5<5 := Int.emod_lt_of_pos _ (by decide)
  have C := h (j%5).toNat (by omega)
  have hEq : ((j%5).toNat:Int)=j%5 := by omega
  rw [hEq] at C
  calc
    e j=e (j%5+5*(j/5)) := congrArg e (Int.emod_add_mul_ediv _ _).symm
    _=e (j%5) := zz _ _
    _=e 0 := C

def number (n : Nat) : Nat := n*((3*n+1)/2)
def offsetCode (n i : Nat) : Nat := n+i/n
def anchorCode (n i : Nat) : Nat := 2*(i%n)+offsetCode n i%2

theorem code_valid (n : Nat) (hn : 0<n) (i : Nat) (hi : i<number n) :
    anchorCode n i<2*n ∧ (offsetCode n i)%2=(anchorCode n i)%2 ∧
      n≤offsetCode n i ∧ 2*offsetCode n i<5*n := by
  have hi' : i<n*((3*n+1)/2) := hi
  have hx : i/n<(3*n+1)/2 :=
    (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_comm _ _ ▸ hi')
  have hM := Nat.mod_lt i hn
  have h2 := Nat.mod_lt (offsetCode n i) (by decide : 0<2)
  unfold anchorCode offsetCode at *
  generalize _hD : i/n=d at hx h2 ⊢
  omega

theorem code_exhaustive (n : Nat) (hn : 0<n) (s a : Nat)
    (hs : s<2*n) (hp : a%2=s%2) (hl : n≤a) (hu : 2*a<5*n) :
    ∃ i, i<number n ∧ anchorCode n i=s ∧ offsetCode n i=a := by
  let k := s/2
  let t := a-n
  let i := k+n*t
  have hK : k<n := by omega
  have hT : t<(3*n+1)/2 := by omega
  have hi : i<number n := by
    have h := Nat.mul_le_mul_left n (show t+1≤(3*n+1)/2 by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    unfold number i
    omega
  have hMod : i%n=k := by unfold i; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hK]
  have hDiv : i/n=t := by
    unfold i
    rw [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hK,Nat.zero_add]
  have hOff : offsetCode n i=a := by unfold offsetCode; rw [hDiv]; omega
  refine ⟨i,hi,?_,hOff⟩
  unfold anchorCode
  rw [hMod,hOff,hp]
  unfold k
  omega

theorem codes_injective (n i j : Nat)
    (hA : anchorCode n i=anchorCode n j) (hO : offsetCode n i=offsetCode n j) : i=j := by
  unfold anchorCode at hA
  rw [hO] at hA
  have hm : i%n=j%n := by omega
  unfold offsetCode at hO
  have hd : i/n=j/n := by omega
  have hi := Nat.mod_add_div i n
  have hj := Nat.mod_add_div j n
  rw [hm,hd,hj] at hi
  exact hi.symm

def vertexSets (P : Int→Completion×Completion) (n : Int) (w : Phase5 Completion)
    (S : C→Prop) : Prop :=
  ∃ c q : C, RawInscribed P n w c q ∧ ∀ v, S v ↔ v∈vertices w c q

theorem odd_cardinality_at_phase (P : Int→Completion×Completion) (n : Nat) (hn : 0<n)
    (hOdd : n%2=1) (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*(n:Int) → 0<(P j).2)
    (hNon : ∀ j : Int, 0<j → j<20*(n:Int) → P j≠(1,0)) :
    let w := unitPhase5 P n (by omega) h0 hN ha hu hs
    ∃ F : Fin (number n) → (C→Prop),
      (∀ i j, F i=F j → i=j) ∧
      ∀ S, vertexSets P n w S ↔ ∃ i, F i=S := by
  classical
  have hnI : (0:Int)<n := by omega
  let w := unitPhase5 P n hnI h0 hN ha hu hs
  let anc (i : Fin (number n)) : Int := (anchorCode n i.val:Int)
  let off (i : Fin (number n)) : Int := (offsetCode n i.val:Int)
  have hData (i : Fin (number n)) : OffsetData P n w (anc i) (fun _ => off i) := by
    obtain ⟨hA,hP,hE,hUp⟩ := code_valid n hn i.val i.isLt
    apply (constant_offset_exact P n hnI h0 hN ha hu hs (anc i) (off i)).mpr
    unfold anc off
    refine ⟨by omega,by omega,?_,by omega,by omega⟩
    exact_mod_cast hP
  have build (i : Fin (number n)) :
      ∃ c q : C, RawInscribed P n w c q ∧ Anchored P n w c q (anc i) 0 (fun _ => off i) :=
    offsets_produce_raw P n hnI h0 hN ha hu hs (anc i) _ (hData i)
  let center (i : Fin (number n)) : C := Classical.choose (build i)
  let rot (i : Fin (number n)) : C := Classical.choose (Classical.choose_spec (build i))
  have hBuild (i : Fin (number n)) :
      RawInscribed P n w (center i) (rot i) ∧
      Anchored P n w (center i) (rot i) (anc i) 0 (fun _ => off i) :=
    Classical.choose_spec (Classical.choose_spec (build i))
  let F (i : Fin (number n)) (v : C) : Prop := v∈vertices w (center i) (rot i)
  refine ⟨F,?_,?_⟩
  · intro i j he
    have hS (v : C) : v∈vertices w (center i) (rot i) ↔ v∈vertices w (center j) (rot j) :=
      Iff.of_eq (congrFun he v)
    have hh := (anchored_same_set_iff P n hnI h0 hN ha hu hs (center i) (rot i) (center j) (rot j)
      (hBuild i).1.1 (hBuild j).1.1 (anc i) 0 (anc j) 0 _ _ (hBuild i).2 (hBuild j).2).mp hS
    have he1 := congrFun hh.2 0
    have hA : anchorCode n i.val=anchorCode n j.val := by
      have h := hh.1
      unfold anc at h
      omega
    have hO : offsetCode n i.val=offsetCode n j.val := by
      unfold off at he1
      omega
    exact Fin.ext (codes_injective n i.val j.val hA hO)
  · intro S
    constructor
    · rintro ⟨c,q,hRaw,hSet⟩
      obtain ⟨s,k,e,hd,hAnch⟩ := raw_inscribed_offsets P n hnI h0 hN ha hu hs c q hRaw
      have eC : e=fun _ => e 0 := periodic_five_const e hd.2.2.2.1
        (odd_positive_offsets_constant P n hn hOdd h0 hN ha hu hs hNon s e hd)
      have he := (constant_offset_exact P n hnI h0 hN ha hu hs s (e 0)).mp (eC ▸ hd)
      obtain ⟨hs0,hsB,hp,hN0,hUp⟩ := he
      have hPos : 0≤e 0 := by omega
      have hSn : s.toNat<2*n := by omega
      have hEn : n≤(e 0).toNat := by omega
      have huE : 2*(e 0).toNat<5*n := by omega
      have hpN : (e 0).toNat%2=s.toNat%2 := by omega
      obtain ⟨i,hi,ha',he'⟩ := code_exhaustive n hn s.toNat (e 0).toNat hSn hpN hEn huE
      let j : Fin (number n) := ⟨i,hi⟩
      have hAn : anc j=s := by change (anchorCode n i:Int)=s; rw [ha']; omega
      have hEn : off j=e 0 := by change (offsetCode n i:Int)=e 0; rw [he']; omega
      have hVs := (anchored_same_set_iff P n hnI h0 hN ha hu hs (center j) (rot j) c q
        (hBuild j).1.1 hRaw.1 (anc j) 0 s k _ e (hBuild j).2 hAnch).mpr
        ⟨hAn,by rw [hEn,eC]⟩
      refine ⟨j,funext (fun v => propext (Iff.trans (hVs v) (hSet v).symm))⟩
    · rintro ⟨i,rfl⟩
      exact ⟨center i,rot i,(hBuild i).1,fun v => Iff.rfl⟩


/-- A finite indexing without duplicating vertex sets for any admissible odd order. -/
theorem odd_cardinality (n : Nat) (hn : 0<n) (hOdd : n%2=1) :
    ∃ P : Int→Completion×Completion,
      ∃ (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
        (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
        (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
        (hs : ∀ j, 0<j → j<10*(n:Int) → 0<(P j).2),
      let w := unitPhase5 P n (by omega) h0 hN ha hu hs
      ∃ F : Fin (n*((3*n+1)/2)) → (C→Prop),
        (∀ i j, F i=F j → i=j) ∧ ∀ S, vertexSets P n w S ↔ ∃ i,F i=S := by
  obtain ⟨P,h0,hN,ha,hu,hs,_,hNon⟩ := CirclePolynomials.exists_primitive_ordered_phase (10*n) (by omega)
  have hCast : ((10*n:Nat):Int)=10*(n:Int) := by omega
  rw [hCast] at hN hs hNon
  refine ⟨P,h0,hN,ha,hu,hs,?_⟩
  exact odd_cardinality_at_phase P n hn hOdd h0 hN ha hu hs (fun j hj hB => hNon j hj (by omega))

end A401089.OddCount
