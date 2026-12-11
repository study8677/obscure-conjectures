import AWGNEighthPairRegularFullSupportRouting
import AWGNThreeRegularSupportCensus

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_pos)

set_option maxHeartbeats 8500000 in
theorem eighth_pair_regular_proper_support_setup {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (w : Nat→CentroidBlock m→R) (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (d : R) (dp : 0<d) (Ad : ∀ j,v (A 1) j= -(d*v (A 0) j))
    (bz : ∀ i,ω (B i)=0) (VI : CoordinateIndependent (fun i=>v (B i)))
    (an : ∀ i,dot (W0 i) (v (A 0))=0) (bn : ∀ i j,dot (W0 i) (v (B j))=0)
    (abor : ∀ i,dot (v (A 0)) (v (B i))=0)
    (f : Fin k→Fin (n+4)→R)
    (afor : ∀ i,dot (v (A 0)) (f i)=0)
    (r : Nat) (p : Fin r→Fin n) (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (α : Nat→Fin 2→R) (αp : ∀ t i,0<α t i) (α1 : ∀ t,finSum (α t)=1)
    (probe : Nat→Fin (n+4)→R) (probeL : ∀ j,RealConverges (fun t=>probe t j) (v (A 0) j))
    (x : Fin (n+4)→R) (xW : ∀ i,dot (W0 i) x=0) (xP : 0<dot x x)
    (c : Fin 3→R) (c0 : ∀ i,0≤c i) (cz : ∃ i,c i=0)
    (ant : x=(fun j=> -(coordinates (fun i=>v (B i)) c j)))
    (sep : ∀ i j,c i=0→0<c j→dot (v (B i)) (v (B j))=0)
    (pol : ∀ i,0<c i→∀ j,dot (v (B i)) (f j)=0) :
    let hw := fr.2.2.2.2.2.2.2.1
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t) (U t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0
    (∀ t,dot (probe t) (P t)=0) →
    (∀ j,RealConverges (fun t=>q t*P t j) (x j)) →
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (A i)) s α q (v (A 0)) x ∧
    (∀ i,RealConverges (fun t=>z t i) 0) ∧
    (∀ i j,RealConverges (fun t=>z t i*Z t (B i) j) (v (B i) j)) ∧
    ∃ l b : Nat,l+b=3 ∧ 0<l ∧ 0<b ∧
    ∃ S : Fin l→Fin 3,∃ T : Fin b→Fin 3,
      Function.Injective S ∧ Function.Injective T ∧
      (∀ i j,S i≠T j) ∧ (∀ i,(∃ j,i=S j) ∨ ∃ j,i=T j) ∧
      (∀ i,0<c (S i)) ∧ x=(fun j=> -(coordinates (fun i=>v (B (S i))) (fun i=>c (S i)) j)) ∧
      let E := Fin.cases (fun j=>v (A 0) j/dot (v (A 0)) (v (A 0))) (fun i=>v (B (S i)))
      CoordinateIndependent E ∧
      (∀ i j,dot (W0 i) (E j)=0) ∧
      (∀ i j,dot (E i) (v (B (T j)))=0) ∧
      ∀ i j,dot (E i) (f j)=0 := by
  intro hw U P q z pO xL
  have ap0 : 0<dot (v (A 0)) (v (A 0)) := centroid_heavy_self_positive _
    (by simpa only [az,AwgnFieldToolkit.zero_add] using mass _ (ag 0))
  have xl : ∃ j,x j≠0 := by
    classical
    by_cases E : ∃ j,x j≠0
    · exact E
    · have V : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>E ⟨j,h⟩))
      rw [V,AwgnFieldProjection.dot_zero_right] at xP
      exact False.elim (by grind only)
  have profA i := inverse_profile_preserves_limits (fun t (_ : Fin 1)=>Z t (A i)) (fun t=>w t (A i)) 0
    (ω (A i)) (v (A i)) (fun t=>w0 t _) (wl _ (ag i)) (vl _ (ag i)) (mass _ (ag i))
  have profB i := inverse_profile_preserves_limits (fun t (_ : Fin 1)=>Z t (B i)) (fun t=>w t (B i)) 0
    (ω (B i)) (v (B i)) (fun t=>w0 t _) (wl _ (bg i)) (vl _ (bg i)) (mass _ (bg i))
  have zL i : RealConverges (fun t=>z t i) 0 := by simpa only [bz] using (profB i).1
  have nz : ∃ i,0<c i := by
    by_cases H : ∃ i,0<c i
    · exact H
    · have zc : c=(fun _=>0) := by
        funext i
        have W := c0 i
        have P : ¬0<c i := fun q=>H ⟨i,q⟩
        grind only
      rw [zc] at ant
      have Z : coordinates (fun i=>v (B i)) (fun _=>0)=(fun _=>0) := by
        funext j
        simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
      rw [Z] at ant
      have E : x=(fun _=>0) := by rw [ant];funext j;grind only
      obtain ⟨j,h⟩:=xl
      exact False.elim (h (congrFun E j))
  obtain ⟨l,b,sizes,lp,bp,Active,T,Si,Ti,dis,Sc,_,part,SI,_,TS,rep⟩ :=
    three_regular_polar_proper_support_census (fun i=>v (B i)) VI c c0 nz cz sep
  let N := fun j=>v (A 0) j/dot (v (A 0)) (v (A 0))
  have Eq : N=(fun j=>(1/dot (v (A 0)) (v (A 0)))*v (A 0) j) := by funext j;dsimp [N];grind only
  have pos : 0<dot N N := by
    have J := inverse_positive_of_positive _ ap0
    rw [Eq,dot_scale_right_real,dot_scale_left_real]
    exact mul_pos J (mul_pos J ap0)
  have no i : dot N (v (B i))=0 := by rw [Eq,dot_scale_left_real,abor,AwgnFieldToolkit.mul_zero]
  have wp i j : dot (W0 i) (Fin.cases N (fun l=>v (B (Active l))) j)=0 := by
    refine Fin.cases ?_ (fun l=>bn i (Active l)) j
    change dot (W0 i) N=0
    rw [Eq,dot_scale_right_real,an,AwgnFieldToolkit.mul_zero]
  have Ei := append_singleton_orthogonal_basis_general (fun i=>v (B (Active i))) N SI pos (fun i=>no (Active i))
  have PA : normalizedPhysicalPairPacket W (fr.2.2.2.2.2.2.2.1) (fun t i=>Z t (A i)) s α q (v (A 0)) x := 
    ⟨αp,physical_opposite_pair_full_normalizer W W0 WL Z o good s K H Q S G fr A ag p hp
      α αp α1 q (fun _=>compact_weight_positive _ _) (fun i=>v (A i)) x xl xW d dp Ad ap0
      probe probeL (fun i=> (profA i).2) xL pO⟩
  refine ⟨PA,zL,(fun i=>(profB i).2),l,b,sizes,lp,bp,Active,T,Si,Ti,dis,part,Sc,?_,Ei,wp,?_,?_⟩
  · rw [ant,rep]
  · intro i j
    refine Fin.cases ?_ (fun l=>?_ ) i
    · exact no (T j)
    · rw [dot_comm]
      exact TS l j
  · intro i j
    refine Fin.cases ?_ (fun l=>pol (Active l) (Sc l) j) i
    change dot N (f j)=0
    rw [Eq,dot_scale_left_real,afor,AwgnFieldToolkit.mul_zero]

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
