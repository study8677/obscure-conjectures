import PentagonResidues
import PhasePolynomial
import UnlabelledChords

namespace A401089.GeometryResidueBridge
open Lean.Grind RationalCauchy ComplexPair SupportFourier SupportGeometry UnlabelledChords
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum TreeReduction PentagonResidues
attribute [local instance] Ring.intCast Semiring.natCast

abbrev C := ComplexPair Completion

def geometricZ (P : Int → Completion × Completion) : C := circleZ P 1

theorem geometricZ_powers (P : Int → Completion × Completion) (h0 : P 0=(1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b)) (k : Nat) :
    geometricZ P ^ k = circleZ P (k:Int) := by
  unfold geometricZ circleZ
  rw [show (1:Int)+1=2 by decide,PhasePolynomial.phase_power P 2 h0 ha]
  congr 2
  omega

theorem geometricZ_exact (P : Int → Completion × Completion) (n : Nat) (_hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hNon : ∀ j : Int, 0<j → j<20*(n:Int) → P j≠(1,0)) :
    IsExactRoot (geometricZ P) (10*n) := by
  constructor
  · rw [geometricZ_powers P h0 ha]
    change circleZ P (((10*n:Nat):Int))=1
    have hM : P (5*(n:Int)+5*(n:Int))=(-1,0) := by
      rwa [show 5*(n:Int)+5*(n:Int)=10*(n:Int) by omega]
    have h := full_turn_circleZ P (5*(n:Int)) 0 hM ha
    have he : (((10*n:Nat):Int))=0+2*(5*(n:Int)) := by omega
    rw [he,h]
    unfold circleZ
    rw [show (0:Int)+0=0 by omega,h0]
    rfl
  · intro k hk hkn hp
    rw [geometricZ_powers P h0 ha] at hp
    have hr := congrArg ComplexPair.re hp
    have hi := congrArg ComplexPair.im hp
    change (P ((k:Int)+(k:Int))).1=1 at hr
    change (P ((k:Int)+(k:Int))).2=0 at hi
    exact hNon _ (by omega) (by omega) (Prod.ext hr hi)

theorem double_re (a : C) : (2:C)*real a.re=a+conj a := by
  apply ComplexPair.ext <;> simp only [re_mul,im_mul,re_real,im_real,re_add,im_add,re_conj,im_conj]
  · change (2:Completion)*a.re-0*0=a.re+a.re
    grind
  · change (2:Completion)*0+0*a.re=a.im + -a.im
    grind

theorem sumR_paired {A : Type} [CommRing A] (ks : List Nat) (a b : Nat → Nat) (f : Nat → A) :
    sumR (pairedTerms (ks.map (fun k => (a k,b k)))) f =
      sumR ks (fun k => f (a k)+f (b k)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change f (a k)+(f (b k)+sumR (pairedTerms (ks.map (fun k => (a k,b k)))) f)=
      f (a k)+f (b k)+sumR ks (fun k => f (a k)+f (b k))
    rw [ih]
    grind

theorem raw_mode_exact (P : Int → Completion × Completion) (n : Nat) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j : Int, 0<j → j<10*(n:Int) → 0<(P j).2)
    (hNon : ∀ j : Int, 0<j → j<20*(n:Int) → P j≠(1,0))
    (e : Int → Int) (he : ∀ j : Int, 0≤j → j<5 → 0≤e j ∧ e j≤10*(n:Int)) :
    let w := unitPhase5 P n (by omega) h0 hN ha hu hs
    sumR (rawTerms n (fun k => (e k).toNat)) (fun j => geometricZ P ^ j) =
      (2:C)*mode w (fun j => (circleZ P (e j)).re) 2 := by
  dsimp only
  let x := geometricZ P
  let v (k : Nat) := (e k).toNat
  let w := unitPhase5 P n (by omega) h0 hN ha hu hs
  have H := geometricZ_exact P n hn h0 hN ha hNon
  have hM : P (5*(n:Int)+5*(n:Int))=(-1,0) := by
    rwa [show 5*(n:Int)+5*(n:Int)=10*(n:Int) by omega]
  change sumR (rawTerms n v) (fun j => x^j)=(2:C)*mode w (fun j => (circleZ P (e j)).re) 2
  let F (k : Nat) := x^(plusExp n v k)+x^(minusExp n v k)
  have hf (k : Nat) (hk : k<5) :
      F k = (2:C)*(real ((circleZ P (e k)).re)*w.atIndex ((k:Int)*2)) := by
    have hk0 : (0:Int)≤k := by omega
    have hk' : (k:Int)<5 := by omega
    have hV : (v k:Int)=e k := Int.toNat_of_nonneg (he k hk0 hk').1
    have hB : v k≤10*n := by have := (he k hk0 hk').2; omega
    have zP (t : Nat) : x^t=circleZ P (t:Int) := geometricZ_powers P h0 ha t
    have hl : x^(plusExp n v k)=circleZ P (4*(n:Int)*(k:Int)+e k) := by
      rw [plusExp,← root_exponent x (10*n) _ H.1,zP]
      congr 1
      simp [Int.natCast_add,Int.natCast_mul,hV]
    have hr : x^(minusExp n v k)=circleZ P (4*(n:Int)*(k:Int)-e k) := by
      rw [minusExp,← root_exponent x (10*n) _ H.1,zP]
      have e' : ((↑(4*n*k+(10*n-v k)):Int))=
          4*(n:Int)*(k:Int)-e k+2*(5*(n:Int)) := by
        simp only [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub hB,hV]
        rw [show ((4:Nat):Int)=4 by rfl,show ((10:Nat):Int)=10 by rfl]
        omega
      rw [e',full_turn_circleZ P (5*(n:Int)) _ hM ha]
    have hw : w.atIndex ((k:Int)*2)=circleZ P (4*(n:Int)*(k:Int)) := by
      unfold w unitPhase5 circleZ
      congr 2
      grind
    have h1 : circleZ P (4*(n:Int)*(k:Int)+e k)=
        w.atIndex ((k:Int)*2)*circleZ P (e k) := by
      rw [hw,circleZ_add P ha]
    have h2 : circleZ P (4*(n:Int)*(k:Int)-e k)=
        w.atIndex ((k:Int)*2)*conj (circleZ P (e k)) := by
      change circleZ P (4*(n:Int)*(k:Int)+ -(e k))=_
      rw [hw,circleZ_add P ha,circleZ_conj P h0 ha hu]
    unfold F
    rw [hl,hr,h1,h2,← Semiring.left_distrib,← double_re]
    grind
  unfold rawTerms
  rw [sumR_paired]
  change sumR (List.range 5) F=_
  rw [sumR_congr _ _ _ (fun k hk => hf k (List.mem_range.mp hk)),sumR_mul]
  unfold mode sum5
  change (2:C)*(_+(_+(_+(_+(_+0)))))=(2:C)*((((_+_)+_)+_)+_)
  grind


theorem sumR_split_residues {A : Type} [CommRing A] (f : Nat → A) (q : Nat) (hq : 0<q)
    (terms : List Nat) : sumR terms f =
      sumR (List.range q) (fun r => sumR (residueTerms q r terms) f) := by
  induction terms with
  | nil =>
    change 0=sumR (List.range q) (fun _ => 0)
    rw [sumR_zero]
  | cons a as ih =>
    let tail (r : Nat) := sumR (residueTerms q r as) f
    have hEach (r : Nat) : sumR (residueTerms q r (a::as)) f =
        (if a%q=r then f a else 0)+tail r := by
      by_cases hr : a%q=r
      · rw [ite_eq_left hr]
        simp [residueTerms,hr,tail,sumR]
      · rw [ite_eq_right hr]
        simp [residueTerms,hr,tail]
        grind
    rw [sumR_congr _ _ _ (fun j _ => hEach j),sumR_add]
    have hI : sumR (List.range q) (fun r => if a%q=r then f a else 0)=f a := by
      have H (r : Nat) : (if a%q=r then f a else 0) = (if r=a%q then f a else 0) := by
        by_cases h : r=a%q <;> simp [eq_comm,h]
      rw [sumR_congr _ _ _ (fun j _ => H j)]
      exact sumR_one_key _ List.nodup_range _ (List.mem_range.mpr (Nat.mod_lt a hq)) _
    rw [hI,← ih]
    rfl

theorem normalized_sums_imply_raw_zero {A : Type} [CommRing A] (x : A) (q m : Nat)
    (hq : 0<q) (hm : 0<m) (hx : x^(q*m)=1) (hOne : (1:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hB : ∀ j∈terms, j<q*m)
    (hZ : ∀ r, r<q → sumR (normalizedTerms q r terms) (fun j => (x^q)^j)=0) :
    sumR terms (fun j => x^j)=0 := by
  rw [sumR_split_residues _ q hq]
  apply sumR_all_zero
  intro r hr
  have H := List.mem_range.mp hr
  exact (residue_power_sum_iff_normalized x q m r hq hm H hx hOne dom terms hB).mpr (hZ r H)

theorem mode_iff_residue_zero (P : Int → Completion × Completion) (n : Nat) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j : Int, 0<j → j<10*(n:Int) → 0<(P j).2)
    (hNon : ∀ j : Int, 0<j → j<20*(n:Int) → P j≠(1,0))
    (e : Int → Int) (he : ∀ j : Int, 0≤j → j<5 → 0≤e j ∧ e j≤10*(n:Int)) :
    let w := unitPhase5 P n (by omega) h0 hN ha hu hs
    let q := n/(n.gcd 3)
    mode w (fun j => (circleZ P (e j)).re) 2=0 ↔
      ∀ r, r<q → sumR (normalizedTerms q r (rawTerms n (fun k => (e k).toNat)))
        (fun j => (geometricZ P ^ q)^j)=0 := by
  dsimp only
  let d := n.gcd 3
  let q := n/d
  let x := geometricZ P
  let terms := rawTerms n (fun k => (e k).toNat)
  let w := unitPhase5 P n (by omega) h0 hN ha hu hs
  have hX := geometricZ_exact P n hn h0 hN ha hNon
  have hMode := raw_mode_exact P n hn h0 hN ha hu hs hNon e he
  have hD : 0<d := Nat.gcd_pos_of_pos_left 3 hn
  have hDiv : d∣n := Nat.gcd_dvd_left n 3
  have hq : 0<q := Nat.div_pos (Nat.le_of_dvd hn hDiv) hD
  have hM : q*(10*d)=10*n := by
    have h := Nat.div_mul_cancel hDiv
    calc
      q*(10*d)=10*(q*d) := by grind
      _=10*n := by rw [h]
  have hInt := PhasePolynomial.cauchy_complex_int_nonzero
  change mode w (fun j => (circleZ P (e j)).re) 2=0 ↔
    ∀ r, r<q → sumR (normalizedTerms q r terms) (fun j => (x^q)^j)=0
  constructor
  · intro hh
    have hZ : sumR terms (fun j => x^j)=0 := by rw [hMode,hh,Semiring.mul_zero]
    have hE (k : Nat) (hk : k<5) : (e (k:Int)).toNat≤10*n := by
      have h := (he k (by omega) (by omega)).2
      omega
    exact (pentagon_residue_split x n hn hX hInt no_zero_divisors _ hE hZ).2
  · intro hh
    have hOne : (1:C)≠0 := by simpa only [Ring.intCast_one] using hInt 1 (by decide)
    have hTwo : (2:C)≠0 := hInt 2 (by decide)
    have hZ := normalized_sums_imply_raw_zero x q (10*d) hq (by omega)
      (hM.symm ▸ hX.1) hOne no_zero_divisors terms
      (fun k hk => hM.symm ▸ rawTerms_bound n hn _ k hk) hh
    rw [hMode] at hZ
    exact (no_zero_divisors _ _ hZ).resolve_left hTwo

theorem inscribed_has_residue_offsets (P : Int → Completion × Completion) (n : Nat) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j : Int, 0<j → j<10*(n:Int) → 0<(P j).2)
    (hNon : ∀ j : Int, 0<j → j<20*(n:Int) → P j≠(1,0))
    (c v : C)
    (raw : RawInscribed P n (unitPhase5 P n (by omega) h0 hN ha hu hs) c v) :
    let w := unitPhase5 P n (by omega) h0 hN ha hu hs
    let q := n/(n.gcd 3)
    ∃ s k : Int, ∃ e : Int → Int, OffsetData P n w s e ∧ Anchored P n w c v s k e ∧
      ∀ r, r<q → sumR (normalizedTerms q r (rawTerms n (fun j => (e j).toNat)))
        (fun j => (geometricZ P ^ q)^j)=0 := by
  obtain ⟨s,k,e,hd,ha'⟩ := raw_inscribed_offsets P n (by omega) h0 hN ha hu hs c v raw
  have he (j : Int) (_hj : 0≤j) (_hj5 : j<5) : 0≤e j ∧ e j≤10*(n:Int) := by
    have h := hd.2.2.1 j
    omega
  exact ⟨s,k,e,hd,ha',(mode_iff_residue_zero P n hn h0 hN ha hu hs hNon e he).mp hd.2.2.2.2.2.1⟩

end A401089.GeometryResidueBridge
