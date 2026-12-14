import RootBoxCutTable1155
import RecoveredRowBase
namespace Recovery1155
structure CheckedRow where
  data : PackedRow
  checked : rootRowOK data.d data.row=true
end Recovery1155
