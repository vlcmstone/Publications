"""Rebuild all three versions with the same dependency-free Node generator."""
from pathlib import Path
import subprocess
subprocess.run(["node", str(Path(__file__).with_suffix(".js"))], check=True)
