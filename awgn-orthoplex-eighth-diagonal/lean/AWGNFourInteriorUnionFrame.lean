import AWGNSecondPhysicalNormalLimits
import AWGNPhysicalOppositePairSetup

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

/-- Restrict to all rows belonging to the selected block family. This
also supplies an embedding of every earlier owner subframe. -/
theorem selected_union_owner_frame {m n r a d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (o : Fin n→CentroidBlock m) (A : Fin a→CentroidBlock m)
    (old : Fin r→Fin n) (oldOwner : ∀ i,∃ j,o (old i)=A j) :
    ∃ l : Nat,∃ p : Fin l→Fin n,∃ ρ : Fin l→Fin a,
      (∀ i,o (p i)=A (ρ i)) ∧ (∀ i j,p i=p j→i=j) ∧
      (∀ i,(∃ j,o i=A j)→∃ k,p k=i) ∧ (∀ i,∃ j,old i=p j) ∧
      ∀ t,CoordinateIndependent (fun i=>W t (p i)) := by
  classical
  let SA := fun i=>decide (∃ j,o i=A j)
  obtain ⟨l,v,f,π,q,eq,hp,hq,ha,hb,hf⟩ := finite_row_owners_three_groups SA (fun _=>false)
  let p := fun i : Fin l=>π (triA i)
  have owners i : ∃ j,o (p i)=A j := of_decide_eq_true (ha i)
  let ρ := fun i=>Classical.choose (owners i)
  have oρ i : o (p i)=A (ρ i) := Classical.choose_spec (owners i)
  have covers i (hi : ∃ j,o i=A j) : ∃ k,p k=i := by
    have yes : SA i=true := decide_eq_true hi
    have H : SA (π (q i))=true := by rwa [hq]
    have prep (j : Fin ((l+v)+f)) (hj : SA (π j)=true) : ∃ k,p k=π j := by
      refine Fin.addCases (fun j=>?_) (fun j=>?_) j hj
      · refine Fin.addCases (fun l _=>⟨l,rfl⟩) (fun l hl=>?_ ) j
        have E := (hb l).1
        change SA (π (triB l))=true at hl
        rw [E] at hl
        contradiction
      · intro hj
        have E := (hf j).1
        change SA (π (triF j))=true at hj
        rw [E] at hj
        contradiction
    obtain ⟨j,hj⟩ := prep (q i) H
    exact ⟨j,hj.trans (hq i)⟩
  have hi t : CoordinateIndependent (fun i=>W t (p i)) :=
    independent_triA_rows (fun i=>W t (π i)) ((orthogonal_residual_reindex_size eq _ π q hp hq (hW t)).choose)
  have pinj i j (h : p i=p j) : i=j := by
    have B := (hp (triA i)).symm.trans ((congrArg q h).trans (hp (triA j)))
    exact Fin.ext (congrArg (fun i : Fin ((l+v)+f)=>i.val) B)
  exact ⟨l,p,ρ,oρ,pinj,covers,fun i=>by
    obtain ⟨j,h⟩ := covers (old i) (oldOwner i)
    exact ⟨j,h.symm⟩,hi⟩

theorem physical_union_normalized_limits {m n r l d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (old : Fin r→Fin n) (p : Fin l→Fin n) (pi : ∀ i j,p i=p j→i=j)
    (covers : ∀ i,∃ j,old i=p j)
    (h0 : ∀ t,CoordinateIndependent (fun i=>W t (old i)))
    (h1 : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (V : Nat→Fin d→R) (w : Nat→R) (v : Fin d→R)
    (norm : ∀ i,dot (W0 i) v=0)
    (P_L : ∀ j,RealConverges (fun t=>w t*orthogonalResidual (fun i=>W t (old i)) (h0 t) (V t) j) (v j)) :
    (∀ j,RealConverges (fun t=>w t*orthogonalResidual (fun i=>W t (p i)) (h1 t) (V t) j) (v j)) ∧
    let u := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    ∀ D,good D→∀ vD : Fin d→R,
      (∀ j,RealConverges (fun t=>u t D*Z t D j) (vD j)) →
      ∀ j,RealConverges (fun t=>u t D*orthogonalResidual (fun i=>W t (p i)) (h1 t) (Z t D) j) (vD j) := by
  classical
  obtain ⟨shr,_,_,_,_,_,og,_,_,_,_,gc,xc,_,_,_,_⟩ := frame
  let N := fun t D=>centroidRawProfile (Z t D)
  have SL i := shr (o i) (og i)
  have gc' t i j : realAbs (axisDefect (W t) i j)≤H*(s t*N t (o i))*(s t*N t (o j)) := by
    have X := gc t i j
    grind only
  have xc' t D (Dg : good D) j : realAbs (dot (Z t D) (W t j))≤Q*(s t*N t (o j))*N t D := by
    have X := xc t D Dg j
    grind only
  have O := physical_owner_orthonormal_limit W W0 WL (fun t i=>N t (o i)) s H SL gc'
  have indep := independent_subframe_of_orthonormal W0 p pi O.1 O.2
  let map := fun i=>Classical.choose (covers i)
  have pm i : old i=p (map i) := Classical.choose_spec (covers i)
  constructor
  · apply enlarged_frame_preserves_compact_macro (fun t i=>W t (p i)) (fun i=>W0 (p i)) h1 indep
      (fun t i=>W t (old i)) h0 map (fun t i=>congrArg (W t) (pm i)) V w v
      (fun i=>WL (p i)) P_L
    exact fun i=>norm (p i)
  · intro u D dg vD vl j
    have uN t : u t D*N t D=1 := compact_weight_profile_mass _ _
    have uL : RealConverges (fun t=>u t D*N t D) 1 := by
      rw [funext uN]
      exact limit_const 1
    exact any_owner_subframe_preserves_normalized_limit W W0 p pi h1 WL s (fun t i=>N t (o i))
      (fun t=>Z t D) (fun t=>N t D) (fun t=>u t D) H Q vD 1 SL
      (fun t=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)) uL vl gc' (fun t=>xc' t _ dg) j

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
