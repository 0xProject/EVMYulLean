import EvmYul.Python
import EvmYul.Wheels

def blobRIP160 (d : String) : String :=
  EvmYul.runPython "EvmYul/EllipticCurvesPy/rip160.py" d

def RIP160 (d : ByteArray) : Except String ByteArray :=
  ByteArray.ofBlob <| blobRIP160 (toHex d)
