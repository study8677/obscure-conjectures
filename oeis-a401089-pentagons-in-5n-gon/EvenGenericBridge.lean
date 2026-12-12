import FourGeometry
import GenericOrbitCount
import OddClassification

namespace A401089.EvenGenericBridge
open Lean.Grind RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords
open GeometryResidueBridge GenericTemplateGeometry GeometryOrbitActions FourGeometry
open PentagonResidues FourMissing OddClassification

def geometricGeneric (a : Nat) (e : Int→Int) : Prop :=
  ∃ (u : Int) (p : Nat) (rev : Bool), (a:Int)≤u ∧ u≤2*(a:Int) ∧
    u%2=(a:Int)%2 ∧ p<5 ∧
    ∀ j:Int, e j=template a u (if rev then (p:Int)-j else j-(p:Int))

theorem template_positive_coords (a u j : Int) (_ha : 0<a) (hl : a≤u) (hu : u≤3*a) :
    template a u j=(if j%5=0 then u else if j%5=1 then 4*a-u else
      if j%5=2 then 6*a-u else if j%5=3 then 5*a else 2*a+u) := by
  unfold template IntGeometry.phase4 IntGeometry.phase6 IntGeometry.phase8
  rw [ite_eq_left (show u≤4*a by omega),ite_eq_left (show u≤6*a by omega),
    ite_eq_left (show u≤8*a by omega)]

theorem template_reflect_parameter (a u j : Int) (ha : 0<a) (hl : a≤u) (hu : u≤3*a) :
    template a u j=template a (4*a-u) (1-j) := by
  rw [template_positive_coords a u j ha hl hu,
    template_positive_coords a (4*a-u) (1-j) ha (by omega) (by omega)]
  have E : (1-j)%5=(1-j%5)%5 := by omega
  rw [E]
  have J : j%5=0 ∨ j%5=1 ∨ j%5=2 ∨ j%5=3 ∨ j%5=4 := by omega
  rcases J with j0|j0|j0|j0|j0 <;> simp [j0] <;> omega

theorem active_residue_iff (n q r : Nat) (hD : q∣n) (v : Nat→Nat) (k : Nat) :
    active n q r v k=true ↔ v k%q=r ∨ (10*n-v k)%q=r := by
  have h1 : q∣10*n := Nat.dvd_mul_left_of_dvd hD 10
  have h2 : q∣4*n*k := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hD 4) k
  rw [active_iff,plusExp_residue n q k hD v]
  have h : minusExp n v k%q=(10*n-v k)%q := by
    rw [minusExp,Nat.mod_mod_of_dvd _ h1,Nat.add_mod,Nat.mod_eq_zero_of_dvd h2,Nat.zero_add,Nat.mod_mod]
  rw [h]

theorem unique_missing_active (n q r j : Nat) (v : Nat→Nat)
    (hm : missingList n q r v=[j]) (k : Nat) (hk : k<5) :
    active n q r v k=true ↔ k≠j := by
  have sub : k∈missingList n q r v ↔ active n q r v k=false := by
    unfold missingList
    simp [hk]
  rw [hm,List.mem_singleton] at sub
  cases a : active n q r v k <;> simp [a] at sub ⊢ <;> assumption

theorem nonself_four_is_generic (P : Int→Completion×Completion) (a : Nat) (ha0 : 0<a)
    (h0 : P 0=(1,0)) (hN : P (20*(a:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<20*(a:Int) → 0<(P j).2)
    (hNon : ∀ j : Int, 0<j → j<40*(a:Int) → P j≠(1,0))
    (s : Int) (e : Int→Int)
    (hd : OffsetData P (2*(a:Int))
      (unitPhase5 P (2*(a:Int)) (by omega) h0 (by rwa [show 10*(2*(a:Int))=20*(a:Int) by omega]) ha hu
        (by intro j hj h; exact hs j hj (by omega))) s e)
    (r j : Nat) (hr0 : 0<r) (hr : r<(2*a)/((2*a).gcd 3)) (hne : r≠(2*a)/((2*a).gcd 3)-r)
    (hj : j<5) (hm : missingList (2*a) ((2*a)/((2*a).gcd 3)) r (fun k => (e (k:Int)).toNat)=[j])
    (hMid : e j=5*(a:Int)) :
    geometricGeneric a e ∧ s%2=(a:Int)%2 := by
  let n := 2*a
  let q := n/(n.gcd 3)
  let v := fun k : Nat => (e (k:Int)).toNat
  let i : Int := (j:Int)-3
  let f := fun k : Int => e (k+i)
  let y := fun k : Nat => (f (k:Int)).toNat
  have hDiv : q∣n := ⟨n.gcd 3,(Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm⟩
  have fd := data_shift P _ _ s i e hd
  have mid : f 3=5*(a:Int) := by unfold f i; rw [show 3+((j:Int)-3)=(j:Int) by omega,hMid]
  have activeF (k : Nat) (hk : k<5) : active n q r y k=true ↔ k≠3 := by
    let K := (((k:Int)+i)%5).toNat
    have hK' : (K:Int)=((k:Int)+i)%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have hK : K<5 := by have H := Int.emod_lt_of_pos ((k:Int)+i) (by decide : (0:Int)<5); omega
    have hy : y k=v K := by
      unfold y v f
      rw [hK']
      exact congrArg Int.toNat (reduce_periodic e hd.2.2.2.1 _)
    rw [active_residue_iff n q r hDiv y k,hy,← active_residue_iff n q r hDiv v K]
    rw [unique_missing_active n q r j v hm K hK]
    unfold K i
    omega
  obtain ⟨u,hl,hh,hT⟩ := aligned_positive_is_template P a ha0 h0 hN ha hu hs hNon s f fd r hr0 hr hne activeF mid
  change OffsetData P (2*(a:Int)) _ s f at fd
  have hTemp := (generic_template_offsets P a u s (by omega) h0 hN ha hu hs (by omega) (by omega)).mp (hT ▸ fd)
  refine ⟨?_,hTemp.2.2.2.2.2⟩
  have field (k : Int) : e k=template a u (k-i) := by
    have T := congrFun hT (k-i)
    change e (k-i+i)=_ at T
    rw [show k-i+i=k by omega] at T
    exact T
  by_cases hu2 : u≤2*(a:Int)
  · let p := (i%5).toNat
    have hp : (p:Int)=i%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    refine ⟨u,p,false,hl,hu2,hTemp.2.2.2.2.1,by have H := Int.emod_lt_of_pos i (by decide : (0:Int)<5); omega,?_⟩
    intro j
    rw [field]
    unfold template
    rw [show (j-i)%5=(j-(p:Int))%5 by rw [hp]; omega]
    simp
  · let p := ((1+i)%5).toNat
    have hp : (p:Int)=(1+i)%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    refine ⟨4*(a:Int)-u,p,true,by omega,by omega,by have H := hTemp.2.2.2.2.1; omega,by
      have H := Int.emod_lt_of_pos (1+i) (by decide : (0:Int)<5); omega,?_⟩
    intro j
    rw [field,template_reflect_parameter a u _ (by omega) hl hh]
    unfold template
    rw [show (1-(j-i))%5=((p:Int)-j)%5 by rw [hp]; omega]
    simp

end A401089.EvenGenericBridge
