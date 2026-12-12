import GeometryResidueBridge
import FullPhaseAssembly

namespace A401089.GeometryMeanLink
open Lean.Grind RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords
open RootCharacterSum PolynomialFrobenius FullPhaseAssembly SignedPairAssembly GeometryResidueBridge
attribute [local instance] Ring.intCast Semiring.natCast

theorem unweighted_eq_geometric_mean (P : Int→Completion×Completion) (n : Nat)
    (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (e : Int→Int) (he : ∀ j, 0≤j → j<5 → 0≤e j ∧ e j≤10*(n:Int)) :
    unweightedSum (geometricZ P) n (fun k => (e k).toNat) =
      (2:C)*real (sum5 (fun j => (circleZ P (e j)).re)) := by
  let x := geometricZ P
  let v (k : Nat) := (e k).toNat
  have hM : P (5*(n:Int)+5*(n:Int))=(-1,0) := by
    rwa [show 5*(n:Int)+5*(n:Int)=10*(n:Int) by omega]
  have hT (k : Nat) (hk : k<5) : x^(v k)+x^(10*n-v k) =
      (2:C)*real (circleZ P (e k)).re := by
    have h := he k (by omega) (by omega)
    have hC : (v k:Int)=e k := Int.toNat_of_nonneg h.1
    have hB : v k≤10*n := by omega
    have hOther : ((10*n-v k:Nat):Int)=-(e k)+2*(5*(n:Int)) := by
      rw [Int.ofNat_sub hB,Int.natCast_mul,hC,show ((10:Nat):Int)=10 by rfl]
      omega
    rw [geometricZ_powers P h0 ha,geometricZ_powers P h0 ha,hC,hOther,
      full_turn_circleZ P (5*(n:Int)) _ hM ha,← circleZ_conj P h0 ha hu,double_re]
  unfold unweightedSum
  rw [sumR_congr _ _ _ (fun k hk => hT k (List.mem_range.mp hk)),sumR_mul]
  unfold sum5
  apply congrArg ((2:C)*·)
  change real _+(real _+(real _+(real _+(real _+0))))=real ((((_+_)+_)+_)+_)
  simp only [real_add]
  grind

theorem positive_full_signed_constant (P : Int→Completion×Completion) (n : Nat) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*(n:Int) → 0<(P j).2)
    (hNon : ∀ j : Int, 0<j → j<20*(n:Int) → P j≠(1,0))
    (s : Int) (e : Int→Int)
    (hd : OffsetData P n (unitPhase5 P n (by omega) h0 hN ha hu hs) s e)
    (r : Nat) (hr0 : 0<r) (hr : r<n/(n.gcd 3)) (hne : r≠n/(n.gcd 3)-r)
    (hLen : (actualPairs n (n/(n.gcd 3)) r (fun k => (e k).toNat)).length=5) :
    ∀ k : Nat, k<5 → e k=e 0 := by
  let x := geometricZ P
  let v (k : Nat) := (e k).toNat
  have he (j : Int) (_hj : 0≤j) (_hj' : j<5) : 0≤e j ∧ e j≤10*(n:Int) := by
    have h := hd.2.2.1 j
    omega
  have hv (k : Nat) (_hk : k<5) : 0<v k ∧ v k<5*n := by
    have h := hd.2.2.1 k
    change 0<(e (k:Int)).toNat ∧ (e (k:Int)).toNat<5*n
    omega
  have hFour := raw_mode_exact P n hn h0 hN ha hu hs hNon e he
  have hZ : sumR (PentagonResidues.rawTerms n v) (fun j => x^j)=0 := by
    rw [hFour,hd.2.2.2.2.2.1,Semiring.mul_zero]
  have hInt := PhasePolynomial.cauchy_complex_int_nonzero
  rcases all_full_constant_or_mean_zero x n hn (geometricZ_exact P n hn h0 hN ha hNon)
    hInt no_zero_divisors v hv hZ r hr0 hr hne hLen with H | H
  · intro k hk
    have h1 := (hd.2.2.1 (k:Int)).1
    have h0 := (hd.2.2.1 0).1
    have hh := H k hk
    change (e (k:Int)).toNat=(e 0).toNat at hh
    omega
  · exfalso
    rw [unweighted_eq_geometric_mean P n h0 hN ha hu e he] at H
    have hTwo : (2:C)≠0 := hInt 2 (by decide)
    have hNull := (no_zero_divisors _ _ H).resolve_left hTwo
    have hRe := congrArg ComplexPair.re hNull
    change sum5 (fun j => (circleZ P (e j)).re)=0 at hRe
    have hPos := hd.2.2.2.2.1
    rw [hRe] at hPos
    grind

end A401089.GeometryMeanLink
