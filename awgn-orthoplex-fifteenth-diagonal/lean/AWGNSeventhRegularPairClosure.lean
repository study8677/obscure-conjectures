import AWGNSeventhDiagonalReduction
import AWGNSeventhRegularPairDeletion
import AWGNRegularPairOrigin

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank countSites VectorBlock ConnectedUnitBlock orthogBlocks swapPivot swap_self)

set_option maxHeartbeats 1200000 in
theorem seventh_diagonal_remove_regular_pair {r : Nat} (hr : 5≤r)
    (X : Nat→Fin ((((r+r)+1)+1)+1)→Fin ((((r+2)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (i j : Fin ((((r+r)+1)+1)+1)) (ij : i≠j)
    (c : R) (cn : c<0) (cp : 0<1-c*c)
    (cc : RealConverges (fun t=>dot (X t j) (X t i)) c)
    (hsmall : ∀ k,k≠i→k≠j→
      RealConverges (fun t=>dot (X t k) (X t i)) 0 ∧ RealConverges (fun t=>dot (X t k) (X t j)) 0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  let s := swapPivot 0 i
  let t := swapPivot ((0:Fin (((r+r)+1)+1)).succ) (s j)
  let p := fun k=>s (t k)
  let q := fun k=>t (s k)
  have ip k : q (p k)=k := by dsimp [p,q,s,t];rw [swap_self,swap_self]
  have iq k : p (q k)=k := by dsimp [p,q,s,t];rw [swap_self,swap_self]
  have s0 : s 0=i := by simp [s,swapPivot]
  have sJ : s j≠0 := by
    intro E
    have P := congrArg s E
    dsimp [s] at P
    rw [swap_self] at P
    change j=s 0 at P
    rw [s0] at P
    exact ij P.symm
  have p0 : p 0=i := by simpa [p,t,swapPivot,Ne.symm sJ] using s0
  have p1 : p ((0:Fin (((r+r)+1)+1)).succ)=j := by
    have eq : t ((0:Fin (((r+r)+1)+1)).succ)=s j := by simp [t,swapPivot]
    change s (t ((0:Fin (((r+r)+1)+1)).succ))=j
    rw [eq]
    exact swap_self _ _ _
  let Z := fun u k=>X u (p k)
  have zcap u k l (ne : k≠l) : (T u*T u)*dot (Z u k) (Z u l)≤K :=
    cap u _ _ (fun E=>ne ((ip k).symm.trans ((congrArg q E).trans (ip l))))
  let a := fun u=>dot (Z u ((0:Fin (((r+r)+1)+1)).succ)) (Z u 0)
  have aL : RealConverges a c := by simpa only [a,Z,p0,p1] using cc
  have oL : RealConverges (fun u=>1-a u*a u) (1-c*c) :=
    limit_sub _ _ _ _ (limit_const 1) (limit_mul _ _ _ _ aL aL)
  let b := (1-c*c)/2
  have b0 : 0<b := by dsimp [b];grind
  obtain ⟨η,η0,eq⟩ := nonnegative_real_is_square b (AwgnFieldToolkit.le_of_lt b0)
  have ηp : 0<η := by
    by_cases E : 0<η
    · exact E
    · have Z : η=0 := by grind only
      rw [Z] at eq
      grind only
  obtain ⟨U,HU⟩ := aL (-c/2) (by grind)
  obtain ⟨V,HV⟩ := oL b b0
  have on : ∃ N,∀ u,N≤u→a u≤0 ∧ η*η≤1-a u*a u := by
    refine ⟨U+V,fun u h=>?_⟩
    have L := (HU u (by omega)).1
    have H := (HV u (by omega)).2
    dsimp [b] at H eq
    grind only
  have normal (k : Fin ((r+r)+1)) :
      RealConverges (fun u=>dot (Z u k.succ.succ) (Z u 0)) 0 ∧
      RealConverges (fun u=>dot (Z u k.succ.succ) (Z u ((0:Fin (((r+r)+1)+1)).succ))) 0 := by
    have ki : p k.succ.succ≠i := by
      rw [←p0]
      intro E
      exact Fin.succ_ne_zero _ ((ip _).symm.trans ((congrArg q E).trans (ip _)))
    have kj : p k.succ.succ≠j := by
      rw [←p1]
      intro E
      exact Fin.succ_ne_zero k (Fin.succ_inj.mp ((ip _).symm.trans ((congrArg q E).trans (ip _))))
    simpa only [Z,p0,p1] using hsmall _ ki kj
  intro ε he
  obtain ⟨N,H⟩ := seventh_diagonal_regular_pair_at_zero hr Z T K η hT ht hk ηp
    (fun u k=>hu u (p k)) zcap on (fun k=>(normal k).1) (fun k=>(normal k).2) φ hφ0 hφ1 ε he
  refine ⟨N,fun u hu=>?_⟩
  have P := H u hu
  have E := ordered_energy_reindex (X u) φ (T u*T u) p q ip iq id id (fun _=>rfl) (fun _=>rfl)
  change orderedTangentEnergy φ (T u*T u) (Z u)=orderedTangentEnergy φ (T u*T u) (X u) at E
  rwa [E] at P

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
