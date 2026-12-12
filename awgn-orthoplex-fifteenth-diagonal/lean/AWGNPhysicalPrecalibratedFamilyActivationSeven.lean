import AWGNManyCenteredGroupsCalibratedWeights
import AWGNSimplexRegularFirstHistoryFive
import AWGNNestedSharpFromActualRate
import AWGNPhysicalFlatCenteredGroup
import AWGNCenteredGroupCoordinateFiber
import AWGNNestedMacroCrossDeficitDominates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos)

structure PhysicalFlatMacroGroup {m n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin (a+1)→CentroidBlock m) (s : Nat→R) (K H Q S G : R)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    where
  α : Nat→Fin (a+1)→R
  ap : ∀ t i,0<α t i
  am : ∀ t,finSum (α t)=1
  w : Nat→R
  wp : ∀ t,0<w t
  wz : RealConverges w 0
  head : Fin d→R
  own : Nat→Fin d→R
  ownL : ∀ j,RealConverges (fun t=>w t*own t j) (head j)
  macroL : ∀ j,RealConverges (fun t=>w t*coordinates
    (fun i=>orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (A i))) (α t) j) (head j)
  within : ∀ i j,RealConverges (fun t=>s t*s t*
    zeroSelfDeficit (fun i=>Z t (A i)) K i j*α t j/α t i) 0
  room : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0

def PhysicalFlatCenteredGroup.toMacro {m n a d : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {A : Fin (a+1)→CentroidBlock m} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G} {v : CentroidBlock m→Fin d→R}
    (P : PhysicalFlatCenteredGroup W Z o good A s K H Q S G fr v) :
    PhysicalFlatMacroGroup W Z o good A s K H Q S G fr :=
  ⟨P.α,P.ap,P.am,P.w,P.wp,P.wz,P.head,P.own,P.ownL,P.macroL,P.within,P.room⟩

set_option maxHeartbeats 20000000 in
theorem physical_precalibrated_centered_family_activate_seven {m n a b c : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R}
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (A : Fin a→CentroidBlock m) (ix : Fin a) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (sp : ∀ t,0<s t)
    (ar : Fin (b+1)→Nat) (idx : ∀ k,Fin (ar k+1)→Fin a)
    (group : Fin a→Fin (b+1)) (slot : ∀ i,Fin (ar (group i)+1))
    (idx_back : ∀ i,idx (group i) (slot i)=i)
    (group_back : ∀ k j,group (idx k j)=k)
    (idx_inj : ∀ k,Function.Injective (idx k))
    (C : ∀ k,Fin (ar k+1)→CentroidBlock m) (at_ix : ∀ k j,A (idx k j)=C k j)
    (P : ∀ k,PhysicalFlatMacroGroup W Z o (fun D=>D∈base) (C k) s K H Q S G fr)
    (T : Fin c→Fin (n+7)→R)
    (Cal : Nat→Fin c→Fin a→R)
    (q : Fin b→R) (qp : ∀ i,0<q i) :
    let U := fun t k=>coordinates (fun j=>Z t (C k j)) ((P k).α t)
    let E := fun i : Fin b=>(P i.succ).head
    (∀ k l,k≠l→RelativeScoreTail (fun t=>dot (U t k) (U t l))
      (fun t=>dot ((P k).own t) ((P l).own t)) K) →
    (∀ k j,RealConverges (fun t=>coordinates
      (fun i=>orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (A i))) (Cal t k) j) (T k j)) →
    (∀ r k i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs
      (Cal t r (idx k i)/((P k).w t*(P k).α t i))≤M) →
    CoordinateIndependent (joinVectors E T) →
    coordinates E q=(fun j=> -((P 0).head j)) →
    Nonempty (ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A (joinVectors E T)) := by
  intro U E rel cp cb ei balance
  let V := fun t i=>orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (A i))
  let owner i : Option (Fin b) := Fin.cases none some (group i)
  let w t k := (P k).w t
  let ref t i := w t (group i)*(P (group i)).α t (slot i)
  have rf t k j : ref t (idx k j)=w t k*(P k).α t j := by
    let i := idx k j
    change w t (group i)*(P (group i)).α t (slot i)=w t k*(P k).α t j
    have h : group i=k := group_back k j
    have back : idx (group i) (slot i)=idx k j := idx_back i
    have align (l k : Fin (b+1)) (h : l=k)
        (x : Fin (ar l+1)) (y : Fin (ar k+1)) (e : idx l x=idx k y) :
        w t l*(P l).α t x=w t k*(P k).α t y := by
      subst k
      rw [idx_inj _ e]
    exact align _ _ h _ _ back
  have rp t i : 0<ref t i := mul_pos ((P (group i)).wp t) ((P (group i)).ap t (slot i))
  have dis k l (ne : k≠l) i j : idx k i≠idx l j := fun h=>
    ne ((group_back k i).symm.trans ((congrArg group h).trans (group_back l j)))
  have cap t i j (ne : i≠j) : dot (Z t (A i)) (Z t (A j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (ag i) (ag j) (fun h=>ne (ai h))
  have cross k l (ne : k≠l) :=
    nested_fine_macro_deficit_limit (fun t=>U t k) (fun t=>U t l)
      (P k).own (P l).own (P k).w (P l).w K (P k).head (P l).head
      (fun t=>le_of_lt ((P k).wp t)) (fun t=>le_of_lt ((P l).wp t))
      (P k).wz (P l).wz (P k).ownL (P l).ownL (rel k l ne)
  have rL := many_centered_groups_flat_reference_entry_rates ar idx
    (fun i=>⟨group i,slot i,idx_back i⟩) idx_inj dis (fun t i=>Z t (A i)) s K
    (fun t k=>(P k).α t) w ref (fun t k j=>(P k).ap t j) (fun t k=>(P k).am t)
    (fun t k=>(P k).wp t) rf cap
    (fun k=>by simpa only [at_ix] using (P k).within) (fun k=>(P k).room)
    (fun k l=> -(dot (P k).head (P l).head)) (fun k l ne=>by simpa only [at_ix] using cross k l ne)
  have fiber i k : group i=k ↔ ∃ j,idx k j=i := by
    constructor
    · intro h
      subst k
      exact ⟨slot i,idx_back i⟩
    · rintro ⟨j,h⟩
      rw [←h,group_back]
  have mac t k j : coordinates (V t) (fun i=>if group i=k then ref t i else 0) j=
      w t k*coordinates (fun i=>V t (idx k i)) ((P k).α t) j := by
    rw [centered_coordinate_fiber (V t) (ref t) group k (idx k) (idx_inj k) (fun i=>fiber i k)]
    simp only [rf,AwgnFieldProjection.coordinates_scale]
  have macL k j : RealConverges (fun t=>coordinates (V t) (fun i=>if group i=k then ref t i else 0) j)
      ((P k).head j) := by
    simpa only [mac,V,at_ix] using (P k).macroL j
  have anchor i : (owner i=none)↔group i=0 :=
    Fin.cases (motive:=fun k=>(Fin.cases none some k=none)↔k=0) (by simp only [Fin.cases_zero])
      (fun _=>by simp only [Fin.cases_succ,Option.some_ne_none,Fin.succ_ne_zero]) (group i)
  have rest i k : (owner i=some k)↔group i=k.succ := by
    refine Fin.cases (motive:=fun j=>(Fin.cases none some j=some k)↔j=k.succ) ?_ ?_ (group i)
    · constructor
      · intro h; cases h
      · intro h; exact (Fin.succ_ne_zero _ h.symm).elim
    · intro j
      constructor
      · intro h; exact congrArg Fin.succ (Option.some.inj h)
      · intro h; exact congrArg some (Fin.succ_inj.mp h)
  have room i : RealConverges (fun t=>s t/ref t i) 0 := by
    obtain ⟨k,j,rfl⟩ : ∃ k j,idx k j=i := ⟨group i,slot i,idx_back i⟩
    simpa only [rf] using (P k).room j
  have cb' r i : ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Cal t r i/ref t i)≤M := by
    obtain ⟨k,j,rfl⟩ : ∃ k j,idx k j=i := ⟨group i,slot i,idx_back i⟩
    simpa only [rf] using cb r k j
  obtain ⟨J,θ,θp,θm,rate,probe,g,cal,gp,small,sr,cL,cRoom⟩ := many_centered_group_calibrated_weights
    (fun t i=>Z t (A i)) V s K ix owner ref rp E T (P 0).head q qp Cal ei
    (fun j=>by simpa only [anchor] using macL 0 j)
    (fun k j=>by simpa only [rest] using macL k.succ j) cp cb' balance rL room
  let τ := fun t=>t+J
  have ts : AwgnBisection.StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  have hs i j (ne : i≠j) : NestedDirectedSharpGauges (fun t=>s (τ t)) (fun t=>θ t i) (fun t=>θ t j)
      (fun t=>K-dot (Z (τ t) (A i)) (Z (τ t) (A j))) := by
    apply directed_sharp_gauges_of_exact_rate _ _ _ _ (fun t=>sp (τ t)) (fun t=>θp t i) (fun t=>θp t j)
    simpa only [zeroSelfDeficit,ne,ite_false,τ] using rate i j
  have p t i : dot (joinVectors E T i) (orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t))
      (coordinates (fun j=>Z (τ t) (A j)) (θ t)))=0 := by
    rw [weighted_projection_residual_commute]
    exact probe t i
  have small' j : RealConverges (fun t=>g t*orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t))
      (coordinates (fun i=>Z (τ t) (A i)) (θ t)) j) 0 := by
    simpa only [weighted_projection_residual_commute] using small j
  exact ⟨⟨τ,ts,θ,θp,θm,rate,p,g,gp,small',sr,fun i j ne=>Or.inr (hs i j ne),cal,cL,cRoom⟩⟩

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
