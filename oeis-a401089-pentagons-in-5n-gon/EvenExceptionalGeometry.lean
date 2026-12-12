import EvenScaledGeneric
import OrbitComplement

namespace A401089.EvenExceptionalGeometry
open Lean.Grind Std RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords
open FullPhaseAssembly FixedRootTables GeometryResidueBridge GeometryMeanLink GeometryOrbitActions OrbitComplement OddClassification
open PolynomialFrobenius RootCharacterSum PentagonResidues SelfNegativeScale PentagonEvenOrbit
open EvenExceptionalCompleteness EvenSelfClassification EvenSemanticLink
attribute [local instance] Ring.intCast Semiring.natCast

def liftOffsets (b : Nat) (t : List Nat) (j : Int) : Int :=
  (b*t[(j%5).toNat]!:Nat)

def geometricMean (P : Int→Completion×Completion) (b : Nat) (t : List Nat) : Completion :=
  sum5 (fun j => (circleZ P (liftOffsets b t j)).re)

theorem lift_periodic (b : Nat) (t : List Nat) (j : Int) :
    liftOffsets b t (j+5)=liftOffsets b t j := by
  unfold liftOffsets
  rw [show (j+5)%5=j%5 by omega]

theorem shape_expected (t : List Nat) (ht : t∈expected 3) :
    ∃ a b c d e : Nat, t=[a,b,c,d,e] := by
  have h := (expected_checked 3 (Or.inr rfl) t ht)
  have H : actualZero (vals 3) t=true := by
    simp only [expectedGood,Bool.and_eq_true] at h
    exact h.1.2
  unfold actualZero at H
  split at H
  · exact ⟨_,_,_,_,_,rfl⟩
  · contradiction

theorem exceptional_fourier_mean_fit (P : Int→Completion×Completion) (n b : Nat) (hb : 0<b)
    (hB : n=b*(2*3))
    (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*(n:Int) → 0<(P j).2)
    (hNon : ∀ j : Int, 0<j → j<20*(n:Int) → P j≠(1,0))
    (t : List Nat) (ht : t∈expected 3) :
    let w := unitPhase5 P n (by have _h := Nat.mul_pos hb (by decide : 0<2*3); omega) h0 hN ha hu hs
    mode w (fun j => (circleZ P (liftOffsets b t j)).re) 2=0 ∧
      geometricMean P b t≠0 ∧
      (∀ j,0<liftOffsets b t j ∧ liftOffsets b t j<5*(n:Int)) ∧
      (∀ j, liftOffsets b t j-liftOffsets b t (j+1)≤2*(n:Int) ∧
        liftOffsets b t (j+1)-liftOffsets b t j≤2*(n:Int) ∧
        2*(n:Int)≤liftOffsets b t j+liftOffsets b t (j+1) ∧
        liftOffsets b t j+liftOffsets b t (j+1)≤8*(n:Int)) := by
  let D : Nat := 3
  have hn : 0<n := by rw [hB]; exact Nat.mul_pos hb (by decide)
  let x := geometricZ P
  let z := x^b
  let e := liftOffsets b t
  let u := fun k : Nat => t[k]!
  let v := fun k : Nat => (e (k:Int)).toNat
  have hx := geometricZ_exact P n hn h0 hN ha hNon
  have hN60 : 10*n=b*60 := by rw [hB]; grind
  have hZ : IsExactRoot z 60 := root_power_block x b 60 hb (hN60 ▸ hx)
  have hInt := PhasePolynomial.cauchy_complex_int_nonzero
  obtain ⟨a,c,d,f,g,hT⟩ := shape_expected t ht
  have four := expected_semantic 3 a c d f g (Or.inr rfl) z hZ hInt no_zero_divisors (hT ▸ ht)
  have ds := (expected_decode 3 a c d f g (Or.inr rfl) (hT ▸ ht)).1
  have hBounds (k : Nat) (hk : k<5) : 0<u k ∧ u k<30 := by
    have hm : u k∈[a,c,d,f,g] := by
      unfold u
      rw [hT]
      have H : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
      rcases H with rfl|rfl|rfl|rfl|rfl <;> first | exact List.mem_cons_self | simp
    exact domain_bounds (ds _ hm)
  have hScale (k : Nat) (hk : k<5) : v k=b*u k := by
    unfold v e liftOffsets u
    rw [show ((k:Int)%5).toNat=k by omega]
    exact Int.toNat_natCast _
  have hl (j : Int) : 0<e j ∧ e j<5*(n:Int) := by
    let k := (j%5).toNat
    have H := Int.emod_lt_of_pos j (by decide : (0:Int)<5)
    have hk : k<5 := by omega
    have h1 := hBounds k hk
    have h2 := Nat.mul_lt_mul_of_pos_left h1.2 hb
    have h3 := Nat.mul_pos hb h1.1
    have h4 : b*30=5*n := by rw [hB]; grind
    rw [h4] at h2
    change 0<((b*u k:Nat):Int) ∧ _
    change 0<((b*u k:Nat):Int) ∧ ((b*u k:Nat):Int)<5*(n:Int)
    omega
  have hvb (k : Nat) (hk : k<5) : u k≤60 := by have h := (hBounds k hk).2; omega
  have eqs (k : Nat) (hk : k<5) : e (k:Int)=((b*u k:Nat):Int) := by
    unfold e liftOffsets u
    rw [Int.emod_eq_of_lt (by omega : (0:Int)≤k) (by omega : (k:Int)<5)]
    simp
  have Raw : sumR (rawTerms n v) (fun j => x^j)=0 := by
    have hRF := rawTerms_fixed true 3 u hvb
    change rawTerms (2*3) u=_ at hRF
    rw [rawTerms_congr n v (fun k => b*u k) hScale,hB,rawSum_scale,hRF]
    have eq (k : Nat) (_hk : k<5) : u k=([a,c,d,f,g] : List Nat)[k]! := by unfold u; rw [hT]
    rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),eq 4 (by decide)]
    exact four.1
  have hMean0 : unweightedSum x n v≠0 := by
    rw [unweightedScale x b (2*3) n hB v u hScale,← even_meanSum_eq z 3 hZ.1 u hvb]
    have eq (k : Nat) (_hk : k<5) : u k=([a,c,d,f,g] : List Nat)[k]! := by unfold u; rw [hT]
    rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),eq 4 (by decide)]
    exact four.2.1
  have hE (j : Int) (_hj : 0≤j) (_hj' : j<5) : 0≤e j ∧ e j≤10*(n:Int) := by
    have q := hl j
    omega
  rw [raw_mode_exact P n hn h0 hN ha hu hs hNon e hE] at Raw
  rw [unweighted_eq_geometric_mean P n h0 hN ha hu e hE] at hMean0
  have hTwo : (2:C)≠0 := hInt 2 (by decide)
  refine ⟨(no_zero_divisors _ _ Raw).resolve_left hTwo,?_,hl,?_⟩
  · intro h
    apply hMean0
    rw [show sum5 (fun j => (circleZ P (e j)).re)=0 from h]
    change (2:C)*0=0
    rw [Semiring.mul_zero]
  · intro j
    let k := (j%5).toNat
    have K : (k:Int)=j%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have hk : k<5 := by have H := Int.emod_lt_of_pos j (by decide : (0:Int)<5); omega
    have ej : e j=e k := by rw [K]; exact reduce_periodic e (lift_periodic b t) j
    let k' := (k+1)%5
    have hk' : k'<5 := Nat.mod_lt _ (by decide)
    have en : e (j+1)=e k' := by
      have hC : (k':Int)=(j+1)%5 := by unfold k'; omega
      rw [hC]; exact reduce_periodic e (lift_periodic b t) (j+1)
    change e j-e (j+1)≤2*(n:Int) ∧ e (j+1)-e j≤2*(n:Int) ∧
      2*(n:Int)≤e j+e (j+1) ∧ e j+e (j+1)≤8*(n:Int)
    rw [ej,en,eqs k hk,eqs k' hk']
    have T := four.2.2
    simp only [PentagonEvenOrbit.contained,Bool.and_eq_true] at T
    have u1 (k : Nat) (_hk : k<5) : u k=([a,c,d,f,g] : List Nat)[k]! := by unfold u; rw [hT]
    have fita : PentagonEvenOrbit.fits 3 (u k) (u k')=true := by
      have h : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
      rcases h with H|H|H|H|H <;> rw [u1 k hk,u1 k' hk'] <;>
        simp [k',H,T.1.1.1.1,T.1.1.1.2,T.1.1.2,T.1.2,T.2]
    simp only [PentagonEvenOrbit.fits,Bool.and_eq_true,decide_eq_true_eq] at fita
    have h11 := Nat.mul_le_mul_left b fita.1.1.1
    have h12 := Nat.mul_le_mul_left b fita.1.1.2
    have h13 := Nat.mul_le_mul_left b fita.1.2
    have h14 := Nat.mul_le_mul_left b fita.2
    rw [Nat.mul_add,show b*(4*3)=2*n by rw [hB]; grind] at h11 h12
    rw [Nat.mul_add,show b*(4*3)=2*n by rw [hB]; grind] at h13
    rw [Nat.mul_add,show b*(16*3)=8*n by rw [hB]; grind] at h14
    omega


theorem lift_complement (b n : Nat) (hB : n=b*(2*3)) (t : List Nat) (ht : t∈expected 3) :
    liftOffsets b (complement 3 t)=fun j => 5*(n:Int)-liftOffsets b t j := by
  obtain ⟨a,c,d,f,g,rfl⟩ := shape_expected t ht
  have dh := (expected_decode 3 a c d f g (Or.inr rfl) ht).1
  funext j
  let k := (j%5).toNat
  have hk : k<5 := by
    have H := Int.emod_lt_of_pos j (by decide : (0:Int)<5)
    omega
  have hB' : 5*n=b*30 := by rw [hB]; grind
  have general (v : Nat) (hv : v<30) :
      ((b*(30-v):Nat):Int)=5*(n:Int)-((b*v:Nat):Int) := by
    rw [Nat.mul_sub_left_distrib,Int.ofNat_sub (Nat.mul_le_mul_left b (by omega)),← hB']
    omega
  have eq : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
  have bound (v : Nat) (hv : v∈[a,c,d,f,g]) : v<30 := (domain_bounds (dh v hv)).2
  change ((b*(complement 3 [a,c,d,f,g])[k]!:Nat):Int)=5*(n:Int)-((b*([a,c,d,f,g] : List Nat)[k]!:Nat):Int)
  rcases eq with H|H|H|H|H
  · rw [H]; exact general a (bound a (by simp))
  · rw [H]; exact general c (bound c (by simp))
  · rw [H]; exact general d (bound d (by simp))
  · rw [H]; exact general f (bound f (by simp))
  · rw [H]; exact general g (bound g (by simp))

noncomputable def selector (P : Int→Completion×Completion) (b : Nat) (t : List Nat) : Bool := by
  classical
  exact decide (0<geometricMean P b t)

theorem selector_spec (P : Int→Completion×Completion) (b : Nat) (t : List Nat) :
    selector P b t=true ↔ 0<geometricMean P b t := by
  classical
  simp [selector]

theorem selector_flip (P : Int→Completion×Completion) (n b : Nat) (hb : 0<b)
    (hB : n=b*(2*3))
    (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*(n:Int) → 0<(P j).2)
    (hNon : ∀ j : Int, 0<j → j<20*(n:Int) → P j≠(1,0)) :
    ∀ t∈expected 3, selector P b (complement 3 t)= !(selector P b t) := by
  intro t ht
  have hZero := (exceptional_fourier_mean_fit P n b hb hB h0 hN ha hu hs hNon t ht).2.1
  have hSep : geometricMean P b (complement 3 t)= -geometricMean P b t := by
    unfold geometricMean
    rw [lift_complement b n hB t ht]
    exact complement_geom_mean P n h0 hN ha hu (liftOffsets b t)
  cases h : selector P b t with
  | false =>
    have hNo : ¬0<geometricMean P b t := fun H => Bool.noConfusion
      (((selector_spec P b t).mpr H).symm.trans h)
    apply (selector_spec P b (complement 3 t)).mpr
    rw [hSep]
    grind
  | true =>
    have hP := (selector_spec P b t).mp h
    cases H : selector P b (complement 3 t)
    · rfl
    · have hQ := (selector_spec P b (complement 3 t)).mp H
      rw [hSep] at hQ
      grind

theorem positive_exceptional_counts (P : Int→Completion×Completion) (n b : Nat) (hb : 0<b)
    (hB : n=b*(2*3))
    (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*(n:Int) → 0<(P j).2)
    (hNon : ∀ j : Int, 0<j → j<20*(n:Int) → P j≠(1,0)) :
    ((parityList 0).filter (selector P b)).length=20 ∧
      ((parityList 1).filter (selector P b)).length=5 ∧
      ((expected 3).filter (selector P b)).length=45 :=
  exceptional_half_counts (selector P b) (selector_flip P n b hb hB h0 hN ha hu hs hNon)

end A401089.EvenExceptionalGeometry
