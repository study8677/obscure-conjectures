import FourAlignedClassification
import FoldedTemplate
import EvenSelfClassification

namespace A401089.FourGeometry
open Lean.Grind RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords
open GeometryResidueBridge GenericTemplateGeometry FoldedTemplate GeometryOrbitActions
open PentagonResidues PolynomialFrobenius RootCharacterSum FullPhaseAssembly FourAlignedClassification FourMissing
attribute [local instance] Ring.intCast Semiring.natCast

theorem signed_re_offset (P : Int→Completion×Completion) (a : Nat)
    (h0 : P 0=(1,0)) (hN : P (20*(a:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (q r k : Nat) (e : Int→Int) (he : 0≤e k ∧ e k≤20*(a:Int)) :
    (circleZ P ((signedOffset (2*a) q r (fun k => (e (k:Int)).toNat) k):Int)).re=
      (circleZ P (e k)).re := by
  let v := fun k : Nat => (e (k:Int)).toNat
  let w := signedOffset (2*a) q r v
  have vP : (v k:Int)=e k := Int.toNat_of_nonneg he.1
  have lo : v k≤10*(2*a) := by omega
  change (circleZ P ((w k):Int)).re=_
  rcases signed_offset_eq_e_or_other (2*a) q r v k with H | H
  · change w k=v k at H
    rw [H,vP]
  · change w k=10*(2*a)-v k at H
    rw [H,Int.ofNat_sub lo,vP]
    have heq : ((10*(2*a):Nat):Int)-e k= -(e k)+20*(a:Int) := by omega
    rw [heq]
    have h1 := circleZ_mod_equal P a (-(e k)+20*(a:Int)) (-(e k)) hN ha (by simp)
    rw [h1,circleZ_neg_re P h0 ha hu]

theorem aligned_positive_is_template (P : Int→Completion×Completion) (a : Nat) (ha0 : 0<a)
    (h0 : P 0=(1,0)) (hN : P (20*(a:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<20*(a:Int) → 0<(P j).2)
    (hNon : ∀ j : Int, 0<j → j<40*(a:Int) → P j≠(1,0))
    (s : Int) (e : Int→Int)
    (hd : OffsetData P (2*(a:Int))
      (unitPhase5 P (2*(a:Int)) (by omega) h0 (by rwa [show 10*(2*(a:Int))=20*(a:Int) by omega]) ha hu
        (by intro j hj h; exact hs j hj (by omega))) s e)
    (r : Nat) (hr0 : 0<r) (hr : r<(2*a)/((2*a).gcd 3)) (hne : r≠(2*a)/((2*a).gcd 3)-r)
    (hActive : ∀ k : Nat,k<5 → (active (2*a) ((2*a)/((2*a).gcd 3)) r (fun k => (e (k:Int)).toNat) k=true ↔ k≠3))
    (hMid : e 3=5*(a:Int)) :
    ∃ u : Int, (a:Int)≤u ∧ u≤3*(a:Int) ∧ e=template a u := by
  let n := 2*a
  let x := geometricZ P
  let Z := circleZ P
  let q := n/(n.gcd 3)
  let v := fun k : Nat => (e (k:Int)).toNat
  let w := signedOffset n q r v
  have hn : 0<n := by omega
  have hN' : P (10*(n:Int))=(-1,0) := by
    have H : 10*(n:Int)=20*(a:Int) := by omega
    rwa [H]
  have hs' : ∀ j, 0<j → j<10*(n:Int) → 0<(P j).2 := fun j hj h => hs j hj (by omega)
  have hNon' : ∀ j, 0<j → j<20*(n:Int) → P j≠(1,0) := fun j hj h => hNon j hj (by omega)
  have hv (j : Int) : 0≤e j ∧ e j≤20*(a:Int) := by
    have H := hd.2.2.1 j
    omega
  have he (j : Int) (_h0 : 0≤j) (_h1 : j<5) : 0≤e j ∧ e j≤10*(n:Int) := by
    have H := hv j
    omega
  have hR (k : Nat) : (Z ((w k):Int)).re=(Z (e k)).re :=
    signed_re_offset P a h0 hN ha hu q r k e (hv k)
  have hzMode := raw_mode_exact P n hn h0 hN' ha hu hs' hNon' e he
  have hz : sumR (rawTerms n v) (fun j => x^j)=0 := by
    rw [hzMode]
    let wn := unitPhase5 P n (by omega) h0 hN' ha hu hs'
    let wa := unitPhase5 P (2*(a:Int)) (by omega) h0
      (by rwa [show 10*(2*(a:Int))=20*(a:Int) by omega]) ha hu (by
        intro j hj h; exact hs j hj (by omega))
    let f (j : Int) := (circleZ P (e j)).re
    have H : mode wn f 2=mode wa f 2 := by
      unfold mode
      apply sum5_congr
      intro j _ _
      change real (f j)*ofPair (P (4*(n:Int)*(j*2)))=
        real (f j)*ofPair (P (4*(2*(a:Int))*(j*2)))
      rw [show (n:Int)=2*(a:Int) by omega]
    change (2:C)*mode wn f 2=0
    rw [H,show mode wa f 2=0 from hd.2.2.2.2.2.1,Semiring.mul_zero]
  have hB (k : Nat) (_hk : k<5) : v k≤10*n := by
    have hB := (hv k).2
    change (e (k:Int)).toNat≤10*n
    omega
  have hNRoot := geometricZ_exact P n hn h0 hN' ha hNon'
  have hX := aligned_unweighted x n hn hNRoot PhasePolynomial.cauchy_complex_int_nonzero
    no_zero_divisors v hB hz r hr0 hr hne hActive
  let u0 : Int := (w 0:Int)
  have hF (k d : Nat) (h : x^(w k)=x^(w 0+d)) : (Z (e k)).re=(Z (u0+(d:Int))).re := by
    rw [geometricZ_powers P h0 ha,geometricZ_powers P h0 ha] at h
    rw [← hR k]
    change (circleZ P ((w k):Int)).re=_
    rw [h,Int.natCast_add]
  have hp0 : (Z (e 0)).re=(Z u0).re := (hR 0).symm
  have hSigned :
      ∃ t : Int, ∀ k : Nat,k<5 → (Z (e k)).re=(Z (signed a t k)).re := by
    rcases hX with h | h
    · refine ⟨u0,?_⟩
      intro k hk
      have hK : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
      rcases hK with rfl|rfl|rfl|rfl|rfl
      · exact hp0
      · have H := hF 1 (8*n) h.1
        have E : (circleZ P (u0+((8*n:Nat):Int)))=circleZ P (u0-4*(a:Int)) := by
          apply circleZ_mod_equal P a _ _ hN ha
          have Q : u0+((8*n:Nat):Int)=(u0-4*(a:Int))+20*(a:Int) := by omega
          rw [Q]; simp
        exact H.trans (congrArg ComplexPair.re E)
      · have H := hF 2 (7*n) h.2.1
        have E : (circleZ P (u0+((7*n:Nat):Int)))=circleZ P (u0-6*(a:Int)) := by
          apply circleZ_mod_equal P a _ _ hN ha
          have Q : u0+((7*n:Nat):Int)=(u0-6*(a:Int))+20*(a:Int) := by omega
          rw [Q]; simp
        exact H.trans (congrArg ComplexPair.re E)
      · rw [show ((3:Nat):Int)=3 by rfl,hMid]
        rfl
      · have H := hF 4 n h.2.2
        have E : (n:Int)=2*(a:Int) := by omega
        rw [E] at H
        exact H
    · refine ⟨-u0,?_⟩
      intro k hk
      have hK : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
      rcases hK with rfl|rfl|rfl|rfl|rfl
      · exact hp0.trans (circleZ_neg_re P h0 ha hu u0).symm
      · have H := hF 1 (2*n) h.1
        have E : (Z (u0+((2*n:Nat):Int))).re=(Z (-u0-4*(a:Int))).re := by
          have Q : -u0-4*(a:Int)= -(u0+((2*n:Nat):Int)) := by omega
          rw [Q,circleZ_neg_re P h0 ha hu]
        exact H.trans E
      · have H := hF 2 (3*n) h.2.1
        have E : (Z (u0+((3*n:Nat):Int))).re=(Z (-u0-6*(a:Int))).re := by
          have Q : -u0-6*(a:Int)= -(u0+((3*n:Nat):Int)) := by omega
          rw [Q,circleZ_neg_re P h0 ha hu]
        exact H.trans E
      · rw [show ((3:Nat):Int)=3 by rfl,hMid]
        rfl
      · have H := hF 4 (9*n) h.2.2
        have E : (Z (u0+((9*n:Nat):Int))).re=(Z (-u0+2*(a:Int))).re := by
          have hh : circleZ P (-u0+2*(a:Int))=circleZ P (-(u0+((9*n:Nat):Int))) := by
            apply circleZ_mod_equal P a _ _ hN ha
            rw [show -u0+2*(a:Int)= -(u0+((9*n:Nat):Int))+20*(a:Int) by omega]
            simp
          change (circleZ P _).re=(circleZ P _).re
          rw [hh,circleZ_neg_re P h0 ha hu]
        exact H.trans E
  obtain ⟨t,hT⟩ := hSigned
  let u := t%(20*(a:Int))
  have hU : 0≤u ∧ u<20*(a:Int) :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have hFold : e=folded a u := by
    funext j
    let k := (j%5).toNat
    have hj : (k:Int)=j%5 := by
      have H := Int.emod_nonneg j (by decide : (5:Int)≠0)
      exact Int.toNat_of_nonneg H
    have hk : k<5 := by
      have H := Int.emod_lt_of_pos j (by decide : (0:Int)<5)
      omega
    have heq : e j=e (k:Int) := by rw [hj]; exact reduce_periodic e hd.2.2.2.1 j
    have hF : folded a u j=folded a u (k:Int) := by
      unfold folded signed
      rw [hj]
      simp
    rw [heq,hF]
    have hB := hd.2.2.1 (k:Int)
    apply circleZ_closed_injective P a _ _ (by omega) h0 hN ha hu hs (by omega) (fold_bounds a _ (by omega))
    rw [fold_re P a _ h0 hN ha hu]
    have Hu : circleZ P (signed a t k)=circleZ P (signed a u k) := by
      apply circleZ_mod_equal P a _ _ hN ha
      unfold signed u
      split
      · simp
      split
      · rw [Int.sub_emod t (4*(a:Int)),Int.sub_emod (t%(20*(a:Int))) (4*(a:Int)),Int.emod_emod]
      split
      · rw [Int.sub_emod t (6*(a:Int)),Int.sub_emod (t%(20*(a:Int))) (6*(a:Int)),Int.emod_emod]
      split
      · rfl
      · rw [Int.add_emod t (2*(a:Int)),Int.add_emod (t%(20*(a:Int))) (2*(a:Int)),Int.emod_emod]
    exact (hT k hk).trans (congrArg ComplexPair.re Hu)
  have H := folded_positive_lower P a u s (by omega) h0 hN ha hu hs hU.1 hU.2 (hFold ▸ hd)
  exact ⟨u,H.1.1,H.1.2,hFold.trans H.2⟩

end A401089.FourGeometry
