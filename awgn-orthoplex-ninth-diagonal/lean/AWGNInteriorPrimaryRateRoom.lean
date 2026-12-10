import AWGNSecondReferencePhysicalLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

theorem interior_primary_pair_rate_room {d : Nat}
    (old new : Nat→Fin 2→Fin d→R) (P E : Nat→Fin d→R)
    (α u : Nat→Fin 2→R) (w s : Nat→R)
    (v : Fin 2→Fin d→R) (vM : Fin d→R) (c : R)
    (wp : ∀ t,0<w t) (up : ∀ t i,0<u t i) (ap : ∀ t i,0<α t i)
    (αmass : ∀ t,finSum (α t)=1)
    (cp : 0<c) (op : ∀ j,v 1 j= -(c*v 0 j))
    (vp : 0<dot (v 0) (v 0)) (vm : ∃ j,vM j≠0)
    (oldL : ∀ i j,RealConverges (fun t=>u t i*old t i j) (v i j))
    (newL : ∀ i j,RealConverges (fun t=>u t i*new t i j) (v i j))
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (vM j))
    (eL : ∀ j,RealConverges (fun t=>E t j) (v 0 j))
    (mix : ∀ t,P t=coordinates (old t) (α t))
    (ort : ∀ t,dot (E t) (P t)=0)
    (sr : ∀ i,RealConverges (fun t=>s t/u t i) 0) :
    (∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0) ∧
    (∀ i,∃ N,∀ t,N≤t→1≤w t*(dot (E t) (new t 0)-dot (E t) (new t 1))*α t i) := by
  let h := fun t i=>dot (E t) (old t i)
  let H := fun t i=>dot (E t) (new t i)
  let p := dot (v 0) (v 0)
  let q := dot (v 0) (v 1)
  have qN : q<0 := by
    have E : v 1=(fun j=>(-c)*v 0 j) := by funext j;rw [op];grind only
    unfold q
    rw [E,dot_scale_right_real]
    have P := AwgnFieldToolkit.mul_pos cp vp
    grind only
  have αtwo t : α t 0+α t 1=1 := by
    have Tot := αmass t
    rwa [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at Tot
  have first t : α t 0*h t 0+α t 1*h t 1=0 := by
    have J := ort t
    rw [mix,dot_two_coordinate_mix] at J
    exact J
  have stage (X : Nat→Fin 2→Fin d→R)
      (XL : ∀ i j,RealConverges (fun t=>u t i*X t i j) (v i j)) (i : Fin 2) :
      RealConverges (fun t=>u t i*dot (E t) (X t i)) (dot (v 0) (v i)) := by
    have J := limit_dot _ _ _ _ eL (XL i)
    have Eq : (fun t=>dot (E t) (fun j=>u t i*X t i j))=(fun t=>u t i*dot (E t) (X t i)) := by
      funext t;rw [dot_scale_right_real]
    rwa [Eq] at J
  have loose := opposite_balanced_macro_little_o (fun t=>old t 0) (fun t=>old t 1) P E
    (fun t=>u t 0) (fun t=>u t 1) (fun t=>α t 0) (fun t=>α t 1) (v 0) (v 1) (v 0)
    c cp op vp (oldL 0) (oldL 1) eL (fun t=>AwgnFieldToolkit.le_of_lt (ap t 0))
    (fun t=>AwgnFieldToolkit.le_of_lt (ap t 1)) αtwo
    (fun t j=>by rw [mix];unfold coordinates;rw [AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero];rfl) ort
  obtain ⟨j,jm⟩ := vm
  have rat0 := vanishing_to_nonzero_scale_ratio (fun t=>P t j) (fun t=>u t 0) w _ jm wp (loose.1 j) (pL j)
  have rat1 := vanishing_to_nonzero_scale_ratio (fun t=>P t j) (fun t=>u t 1) w _ jm wp (loose.2 j) (pL j)
  have room := primary_weights_leave_cross_rate_room (fun t=>α t 0) (fun t=>α t 1)
    (fun t=>h t 0) (fun t=>h t 1) s w (fun t=>u t 0) (fun t=>u t 1) p q vp qN
    (fun t=>ap t 0) (fun t=>ap t 1) wp (fun t=>up t 0) (fun t=>up t 1)
    rat0 rat1 (sr 0) (sr 1) (stage old oldL 0) (stage old oldL 1) αtwo ⟨0,fun t _=>first t⟩
  obtain ⟨N,NH⟩ := second_balance_buffer_from_anchor_rates (fun t=>α t 0) (fun t=>α t 1)
    (fun t=>h t 0) (fun t=>h t 1) (fun t=>H t 0) (fun t=>H t 1)
    w (fun t=>u t 0) (fun t=>u t 1) p q vp qN αtwo
    (fun t=>AwgnFieldToolkit.le_of_lt (ap t 0)) (fun t=>AwgnFieldToolkit.le_of_lt (ap t 1)) wp
    (fun t=>up t 0) (fun t=>up t 1) rat0 rat1 (stage old oldL 0) (stage new newL 0)
    (stage old oldL 1) (stage new newL 1) ⟨0,fun t _=>first t⟩
  constructor
  · intro i
    refine Fin.cases room.1 (fun k=>?_) i
    have E : k.succ=(1:Fin 2) := Fin.ext (by change k.val+1=1;have J:=k.isLt;omega)
    rw [E]
    exact room.2
  · intro i
    refine ⟨N,fun t nt=>?_⟩
    refine Fin.cases (NH t nt).1 (fun k=>?_) i
    have E : k.succ=(1:Fin 2) := Fin.ext (by change k.val+1=1;have J:=k.isLt;omega)
    rw [E]
    exact (NH t nt).2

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
