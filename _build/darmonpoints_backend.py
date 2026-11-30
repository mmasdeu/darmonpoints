r"""
Build backend of darmonpoints: the one of setuptools, building with the same
version of Cython that was used to build SageMath.

The extensions of darmonpoints cimport from SageMath (``sage.rings.integer``,
``sage.libs.flint``, ...), and Cython checks, when a module is imported, that
the C declarations it shares with other modules agree, comparing their
signatures as strings. Different versions of Cython may write the same type
differently (for instance ``int [500]`` and ``int [0x1F4]``), and then the
import fails. With pip's build isolation (the default of ``pip install``),
the build would use the latest Cython, so the Cython requirement is pinned
here to the version that built the SageMath of the environment running the
build (read from its compiled modules). Set the environment variable
``DARMONPOINTS_CYTHON`` to a requirement (e.g. ``Cython==3.1.2``) to
override it.
"""

import glob
import os
import re
import sys
import sysconfig

from setuptools import build_meta as _orig
from setuptools.build_meta import *  # noqa: F401,F403


def _site_packages():
    r"""
    The ``site-packages`` directories of the Python environment running the
    build, even when they are not in ``sys.path`` (as with build isolation).
    """
    import site

    dirs = [sysconfig.get_paths()[key] for key in ("purelib", "platlib")]
    for prefix in (os.environ.get("CONDA_PREFIX"), sys.prefix, sys.base_prefix):
        if prefix:
            paths = sysconfig.get_paths(vars={"base": prefix, "platbase": prefix})
            dirs.extend(paths[key] for key in ("purelib", "platlib"))
    try:
        dirs.extend(site.getsitepackages())
    except AttributeError:
        pass
    ans = []
    for d in dirs:
        if d and os.path.isdir(d) and d not in ans:
            ans.append(d)
    return ans


def sage_cython_version():
    r"""
    The version of Cython used to build the SageMath of this environment, or
    ``None`` if it is not found.

    Every module compiled by Cython (3.x) refers to a shared module called
    ``_cython_<version>``, with the dots of the version replaced by
    underscores.
    """
    for d in _site_packages():
        pattern = os.path.join(d, "sage", "rings", "integer*.*")
        for f in glob.glob(pattern):
            if not f.endswith((".so", ".pyd")):
                continue
            with open(f, "rb") as fobj:
                m = re.search(rb"_cython_(\d+)_(\d+)_(\d+[a-z0-9]*)", fobj.read())
            if m:
                return ".".join(x.decode() for x in m.groups())
    return None


def cython_requirement():
    env = os.environ.get("DARMONPOINTS_CYTHON")
    if env:
        return env
    version = sage_cython_version()
    return "Cython==%s" % version if version else "Cython>=3"


def get_requires_for_build_wheel(config_settings=None):
    return ["wheel", cython_requirement()]


def get_requires_for_build_editable(config_settings=None):
    return ["wheel", cython_requirement()]


def get_requires_for_build_sdist(config_settings=None):
    return [cython_requirement()]
