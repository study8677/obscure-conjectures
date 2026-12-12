import EvenExceptionalGeometry

namespace A401089.EvenPartition
open Lean.Grind RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords
open GeometryResidueBridge GenericTemplateGeometry GeometryOrbitActions EvenGenericBridge EvenScaledGeneric
open OddCount OddClassification EvenSelfClassification EvenExceptionalGeometry EvenExceptionalCompleteness

structure Setup (a : Nat) where
  phase : Int→Completion×Completion
  positive : 0<a
  h0 : phase 0=(1,0)
  hN : phase (20*(a:Int))=(-1,0)
  add : ∀ i j, phase (i+j)=OrderedCircle.cmul (phase i) (phase j)
  unit : ∀ j, OrderedCircle.normSq (phase j).1 (phase j).2=1
  upper : ∀ j, 0<j → j<20*(a:Int) → 0<(phase j).2
  exact : ∀ j, 0<j → j<40*(a:Int) → phase j≠(1,0)

noncomputable def Setup.w {a : Nat} (S : Setup a) : Phase5 Completion :=
  unitPhase5 S.phase (2*(a:Int)) (by have h := S.positive; omega) S.h0
    (by simpa only [show 10*(2*(a:Int))=20*(a:Int) by omega] using S.hN)
    S.add S.unit (fun j hj h => S.upper j hj (by omega))

def Setup.data {a : Nat} (S : Setup a) (s : Int) (e : Int→Int) : Prop :=
  OffsetData S.phase (2*(a:Int)) S.w s e

def constKey (a : Nat) (s : Int) (e : Int→Int) : Prop :=
  ∃ u : Int, e=(fun _ => u) ∧ 0≤s ∧ s<4*(a:Int) ∧ u%2=s%2 ∧ 2*(a:Int)≤u ∧ 2*u<10*(a:Int)

def genericKey (a : Nat) (s : Int) (e : Int→Int) : Prop :=
  0≤s ∧ s<4*(a:Int) ∧ s%2=(a:Int)%2 ∧ geometricGeneric a e

def exceptionKey {a : Nat} (S : Setup a) (s : Int) (e : Int→Int) : Prop :=
  ∃ b : Nat, 0<b ∧ a=b*3 ∧ ∃ t∈PentagonEvenOrbit.expected 3,
    e=liftOffsets b t ∧ 0≤s ∧ s<4*(a:Int) ∧
    (∀ j, (liftOffsets b t j)%2=s%2) ∧ 0<geometricMean S.phase b t

theorem data_shift_nat_cast (P : Int→Completion×Completion) (n m : Int) (h : n=m)
    (h0 : P 0=(1,0))
    (hn : 0<n) (hm : 0<m) (hN : P (10*n)=(-1,0)) (hM : P (10*m)=(-1,0))
    (ha : ∀ i j, P (i+j)=OrderedCircle.cmul (P i) (P j))
    (hu : ∀ j, OrderedCircle.normSq (P j).1 (P j).2=1)
    (hs : ∀ j, 0<j → j<10*n → 0<(P j).2) (ht : ∀ j, 0<j → j<10*m → 0<(P j).2)
    (s : Int) (e : Int→Int) :
    OffsetData P n (unitPhase5 P n hn h0 hN ha hu hs) s e ↔
      OffsetData P m (unitPhase5 P m hm h0 hM ha hu ht) s e := by subst m; rfl

theorem even_partition_forward {a : Nat} (S : Setup a) (s : Int) (e : Int→Int)
    (hd : S.data s e) :
    constKey a s e ∨ genericKey a s e ∨ exceptionKey S s e := by
  let n := 2*a
  let D := n.gcd 3
  let q := n/D
  let b := q/2
  let v := fun k : Nat => (e (k:Int)).toNat
  let P := S.phase
  have hn : 0<n := by have h := S.positive; omega
  have hE : n%2=0 := by unfold n; omega
  have hcast : (n:Int)=2*(a:Int) := by unfold n; omega
  have hN : P (10*(n:Int))=(-1,0) := by rw [hcast,show 10*(2*(a:Int))=20*(a:Int) by omega]; exact S.hN
  have hs : ∀ j, 0<j → j<10*(n:Int) → 0<(P j).2 := fun j hj h => S.upper j hj (by omega)
  have hx : ∀ j, 0<j → j<20*(n:Int) → P j≠(1,0) := fun j hj h => S.exact j hj (by omega)
  have hin : OffsetData P n (unitPhase5 P n (by omega) S.h0 hN S.add S.unit hs) s e := by
    apply (data_shift_nat_cast P n _ hcast S.h0 (by omega) (by omega) hN _ S.add S.unit hs _ s e).mpr hd
  have cst (h : ∀ k:Nat,k<5 → e k=e 0) : constKey a s e := by
    have he := periodic_five_const e hin.2.2.2.1 h
    have f := (constant_offset_exact P n (by omega) S.h0 hN S.add S.unit hs s (e 0)).mp (he ▸ hin)
    exact ⟨e 0,he,f.1,by omega,f.2.2.1,by omega,by omega⟩
  have out := positive_even_candidate_types P n hn hE S.h0 hN S.add S.unit hs hx s e hin
  rcases out with C | ⟨r,hr0,hr,hnr,hl,j,hj,hm,hMid⟩ | O
  · exact Or.inl (cst C)
  · right; left
    have hp := (hin.2.2.1 (j:Int)).1
    have mid : e j=5*(a:Int) := by
      change 2*(e (j:Int)).toNat=5*n at hMid
      have h : ((e (j:Int)).toNat:Int)=e (j:Int) := Int.toNat_of_nonneg (by omega)
      omega
    have f := nonself_four_is_generic P a S.positive S.h0 S.hN S.add S.unit S.upper S.exact s e hd
      r j hr0 hr hnr hj hm mid
    exact ⟨hin.1,by have := hin.2.1; omega,f.2,f.1⟩
  · let u := fun k => v k/b
    have hD : D=1 ∨ D=3 := PentagonResidues.gcd_prime_or_one n 3 PentagonResidues.prime_three
    have hDp : 0<D := by omega
    have hNQ : n=q*D := (Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm
    have hQ : q%2=0 := by rcases hD with h|h <;> rw [hNQ,h] at hE <;> omega
    have hQB : q=2*b := by unfold b; omega
    have hA : a=b*D := by
      have h : 2*a=2*(b*D) := by change n=_; rw [hNQ,hQB,Nat.mul_assoc]
      omega
    have hb : 0<b := by
      by_cases h : b=0
      · rw [h,Nat.zero_mul] at hA
        have := S.positive
        omega
      · omega
    have hScale (k : Nat) (hk : k<5) : e k=((b*u k:Nat):Int) := by
      have h := O.1 k hk
      change v k=b*u k at h
      have p := (hin.2.2.1 (k:Int)).1
      have R : ((v k):Int)=e k := Int.toNat_of_nonneg (by omega)
      rw [h] at R
      exact R.symm
    rcases O.2 with G | E
    · have f := positive_scaled_generic P a b D S.positive hb hA hDp S.h0 S.hN S.add S.unit S.upper s e u hd hScale G
      exact Or.inr (Or.inl ⟨hin.1,by have := hin.2.1; omega,f.2,f.1⟩)
    · right; right
      rcases hD with hD | hD
      · change fiveOffsets u∈PentagonEvenOrbit.expected D at E
        rw [hD] at E
        simp [PentagonEvenOrbit.expected] at E
      · have hBD : a=b*3 := by rwa [hD] at hA
        let t := values u
        have hT : t∈PentagonEvenOrbit.expected 3 := by
          change fiveOffsets u∈PentagonEvenOrbit.expected D at E
          rwa [hD] at E
        have eq : e=liftOffsets b t := by
          funext j
          let k := (j%5).toNat
          have hK : (k:Int)=j%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
          have hk : k<5 := by have H := Int.emod_lt_of_pos j (by decide : (0:Int)<5); omega
          have hh : e j=e k := by rw [hK]; exact reduce_periodic e hin.2.2.2.1 j
          rw [hh,hScale k hk]
          have U : t[k]! = u k := by
            have V : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
            rcases V with H|H|H|H|H <;> rw [H] <;> rfl
          unfold liftOffsets
          rw [show (j%5).toNat=k from rfl,U]
        refine ⟨b,hb,hBD,t,hT,eq,hin.1,by have := hin.2.1; omega,?_,?_⟩
        · intro j
          rw [← eq]
          exact (hin.2.2.1 j).2.2
        · unfold geometricMean
          rw [← eq]
          exact hin.2.2.2.2.1


theorem constant_key_data {a : Nat} (S : Setup a) (s : Int) (e : Int→Int)
    (H : constKey a s e) : S.data s e := by
  obtain ⟨u,rfl,h1,h2,h3,h4,h5⟩ := H
  exact (constant_offset_exact S.phase (2*(a:Int)) (by have := S.positive; omega) S.h0
    (by rw [show 10*(2*(a:Int))=20*(a:Int) by omega]; exact S.hN) S.add S.unit
    (fun j hj h => S.upper j hj (by omega)) s u).mpr ⟨h1,by omega,h3,h4,by omega⟩

theorem generic_key_data {a : Nat} (S : Setup a) (s : Int) (e : Int→Int)
    (H : genericKey a s e) : S.data s e := by
  obtain ⟨hs0,hsn,hsP,u,p,r,hu0,hu1,huP,hp,he⟩ := H
  have hd : S.data s (template a u) :=
    (generic_template_offsets S.phase a u s (by have := S.positive; omega) S.h0 S.hN
      S.add S.unit S.upper (by have := S.positive; omega) (by have := S.positive; omega)).mpr
      ⟨hs0,hsn,hu0,by have := S.positive; omega,huP,hsP⟩
  have eq := funext he
  rw [eq]
  cases r
  · exact data_shift S.phase _ _ s (-(p:Int)) _ hd
  · have h := data_shift S.phase _ _ s (p:Int) _ hd
    have g := data_reverse S.phase _ _ s _ h
    have E : (fun j : Int => template a u ((p:Int)-j)) = (fun j : Int => template a u (-j+(p:Int))) := by
      funext j; congr 1; omega
    simp only [ite_true] 
    rw [E]
    exact g

theorem exception_key_data {a : Nat} (S : Setup a) (s : Int) (e : Int→Int)
    (H : exceptionKey S s e) : S.data s e := by
  obtain ⟨b,hb,hA,t,ht,rfl,hs0,hsn,hsP,hM⟩ := H
  let n := 2*a
  let P := S.phase
  have hcast : (n:Int)=2*(a:Int) := by unfold n; omega
  have hn : 0<n := by have := S.positive; omega
  have hN : P (10*(n:Int))=(-1,0) := by rw [hcast,show 10*(2*(a:Int))=20*(a:Int) by omega]; exact S.hN
  have hs : ∀ j, 0<j → j<10*(n:Int) → 0<(P j).2 := fun j hj h => S.upper j hj (by omega)
  have hx : ∀ j, 0<j → j<20*(n:Int) → P j≠(1,0) := fun j hj h => S.exact j hj (by omega)
  have hB : n=b*(2*3) := by unfold n; rw [hA]; grind
  have hF := exceptional_fourier_mean_fit P n b hb hB S.h0 hN S.add S.unit hs hx t ht
  have H : OffsetData P n (unitPhase5 P n (by omega) S.h0 hN S.add S.unit hs) s (liftOffsets b t) :=
    ⟨hs0,by omega,fun j => ⟨(hF.2.2.1 j).1,(hF.2.2.1 j).2,hsP j⟩,lift_periodic b t,hM,hF.1,hF.2.2.2⟩
  exact (data_shift_nat_cast P n _ hcast S.h0 (by omega) (by omega) hN _ S.add S.unit hs _ s _).mp H

theorem even_partition {a : Nat} (S : Setup a) (s : Int) (e : Int→Int) :
    S.data s e ↔ constKey a s e ∨ genericKey a s e ∨ exceptionKey S s e :=
  ⟨even_partition_forward S s e,fun H => H.elim (constant_key_data S s e)
    (fun H => H.elim (generic_key_data S s e) (exception_key_data S s e))⟩


theorem generic_not_constant {a : Nat} (ha : 0<a) (e : Int→Int)
    (h : geometricGeneric a e) : ¬∃ u : Int, e=fun _ => u := by
  obtain ⟨u,p,r,hlo,hhi,hpar,hp,he⟩ := h
  rintro ⟨v,eq⟩
  have e0 : e p=u := by
    rw [he,show (if r then (p:Int)-(p:Int) else (p:Int)-(p:Int))=0 by simp]
    simp [template]
  let k : Int := if r then (p:Int)-3 else (p:Int)+3
  have e3 : e k=5*(a:Int) := by
    rw [he,show (if r then (p:Int)-k else k-p)=3 by cases r <;> simp [k] <;> omega]
    simp [template]
  rw [eq] at e0 e3
  dsimp only at e0 e3
  omega

theorem exception_not_generic {a : Nat} (S : Setup a) (s : Int) (e : Int→Int)
    (H : exceptionKey S s e) : ¬ geometricGeneric a e := by
  obtain ⟨b,hb,hA,t,ht,rfl,_,_,_,_⟩ := H
  intro h
  let v (k : Nat) := t[k]!
  have hScale (k : Nat) (hk : k<5) : liftOffsets b t (k:Int)=((b*v k:Nat):Int) := by
    unfold liftOffsets v
    rw [show ((k:Int)%5).toNat=k by omega]
  have hg := scaled_generic_if_geometric a b 3 hb (by decide) hA _ v hScale h
  obtain ⟨a',c,d,f,g,hT⟩ := shape_expected t ht
  have htEq : values v=t := by unfold values v; rw [hT]; rfl
  rw [htEq,hT] at hg
  exact (expected_decode 3 a' c d f g (Or.inr rfl) (hT ▸ ht)).2.2.2.2.2 hg

theorem exception_not_constant {a : Nat} (S : Setup a) (s : Int) (e : Int→Int)
    (H : exceptionKey S s e) : ¬∃ u : Int, e=fun _ => u := by
  obtain ⟨b,hb,hA,t,ht,rfl,_,_,_,_⟩ := H
  rintro ⟨u,hEq⟩
  obtain ⟨a',c,d,f,g,hT⟩ := shape_expected t ht
  have ab := congrFun hEq 0
  have cb := congrFun hEq 1
  have db := congrFun hEq 2
  have fb := congrFun hEq 3
  have gb := congrFun hEq 4
  rw [hT] at ab cb db fb gb
  change ((b*a':Nat):Int)=u at ab
  change ((b*c:Nat):Int)=u at cb
  change ((b*d:Nat):Int)=u at db
  change ((b*f:Nat):Int)=u at fb
  change ((b*g:Nat):Int)=u at gb
  have eq (v : Nat) (hv : ((b*v:Nat):Int)=u) : a'=v :=
    Nat.eq_of_mul_eq_mul_left hb (by omega)
  exact (expected_decode 3 a' c d f g (Or.inr rfl) (hT ▸ ht)).2.2.2.2.1
    ⟨eq c cb,eq d db,eq f fb,eq g gb⟩

theorem keyed_classes_disjoint {a : Nat} (S : Setup a) (s : Int) (e : Int→Int) :
    ¬(constKey a s e ∧ genericKey a s e) ∧
    ¬(constKey a s e ∧ exceptionKey S s e) ∧
    ¬(genericKey a s e ∧ exceptionKey S s e) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨⟨u,equ,_⟩,H⟩
    exact generic_not_constant S.positive e H.2.2.2 ⟨u,equ⟩
  · rintro ⟨⟨u,equ,_⟩,H⟩
    exact exception_not_constant S s e H ⟨u,equ⟩
  · rintro ⟨G,H⟩
    exact exception_not_generic S s e H G.2.2.2

end A401089.EvenPartition
