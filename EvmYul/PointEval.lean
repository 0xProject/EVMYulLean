import EvmYul.Wheels
import EvmYul.Python

def blobPointEval (data : String) : String :=
  EvmYul.runPython "EvmYul/EllipticCurvesPy/point_evaluation.py" data

def PointEval (data : ByteArray) : Except String ByteArray :=
  match blobPointEval (toHex data) with
    | "error" => .error "PointEval failed"
    | s => ByteArray.ofBlob s
