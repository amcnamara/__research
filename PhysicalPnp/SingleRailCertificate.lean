import PhysicalPnp.SingleRailSAT

/-! Materialize the supplied signed certificate once before inspecting many
stations or numeric names in the emitted file. -/
namespace PhysicalPnp.SingleRailSAT

open WiringSATTriples (board integerSetting)
open WiringTripleRouting (rail integerLift)

private theorem get_tab (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i=f i := by
  simp [Vector.get]

def dataTable (w : Word) : Vector ℤ (stations w) :=
  let rows := board w
  let setting := Vector.ofFn (integerLift rows (integerSetting w))
  let order := rail rows
  Vector.ofFn (WiringSingleRail.installInt order setting.get)

theorem dataTable_get (w : Word) (i : Fin (stations w)) : (dataTable w).get i=reference w i := by
  have tab {n : ℕ} (f : Fin n → ℤ) : (Vector.ofFn f).get=f := funext (get_tab f)
  simp only [dataTable,get_tab,tab]
  rfl

def nameTable (x : Vector ℤ n) : Vector ℤ (n*4) :=
  Vector.ofFn (fun i => WiringNinePhase.Raw.expand x.get (finProdFinEquiv.symm i))

theorem nameTable_get (w : Word) (i : Fin (stations w*4)) :
    (nameTable (dataTable w)).get i=referenceName w i.val := by
  have values : (dataTable w).get=reference w := funext (dataTable_get w)
  simp only [nameTable,get_tab,values]
  change _=WiringSingleRail.onName _ _ i.val
  unfold WiringSingleRail.onName
  split
  · rfl
  · rename_i h
    exact (h i.isLt).elim

end PhysicalPnp.SingleRailSAT
