import EvmYul.Wheels
import EvmYul.Python

def blobSNARKV (data : String) : String :=
  EvmYul.runPython "EvmYul/EllipticCurvesPy/snarkv.py" data

def SNARKV (data : ByteArray) : Except String ByteArray :=
  match blobSNARKV (toHex data) with
    | "error" => .error "SNARKV failed"
    | s => ByteArray.ofBlob s
