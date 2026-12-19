"""Stage the four definitions used by the Hfin identity proof."""
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parent
source = root / "reference" / "hfin"
binding_bytes = (source / "Hfin1500Binding.lean").read_bytes()
archive_bytes = (source / "Hfin1500ArchiveBinding.lean").read_bytes()
assert sha256(binding_bytes).hexdigest() == "3b8967ea08e9f9afb86d1f74c66844be64e67158cb46b6f267e2b2848f787a69"
assert sha256(archive_bytes).hexdigest() == "3926c427f8a882c5b8244057dfe55b326f5d92680828a140614e4a2ff005686d"
binding = binding_bytes.decode()
archive = archive_bytes.decode()
definitions = (
    archive[archive.index("def center "):archive.index("def weight ")],
    binding[binding.index("noncomputable def lowForm "):binding.index("/-- Division by the consumer")],
    archive[archive.index("def rowBudget "):archive.index("theorem hfin_exactBudget ")],
)
path = root / "lean" / "generated" / "CvSL138HfinDefinitionsV1.lean"
path.parent.mkdir(exist_ok=True)
path.write_text(
    "import CvSGramTail2V1\n\n"
    "open Finset\nopen scoped BigOperators ComplexConjugate\n"
    "open AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSMomentBasisV1\n"
    "open AEGIS.CvSCrossCertV1 AEGIS.CvSGramTail2V1\n\n"
    "noncomputable section\n\nnamespace AEGIS.Hfin1500Binding\n\n"
    + "".join(definitions) + "end AEGIS.Hfin1500Binding\n"
)
